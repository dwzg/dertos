//! The registers of the real-time clock. This is the part of the clock that
//! only runs on the processor; the arithmetic it relies on is in the parent
//! module. The board starts the real-time clock in binary mode, reading
//! its counter without the shadow register, with the alarm's interrupt on
//! and its compare over all 32 bits (ADR 0036); this only reads the counter
//! and sets the alarm.

use dertos_kernel::Mirror;

use super::{advanced, imminent, reached, target};
use crate::nvic::bit_of;

/// The registers, by their place in bytes.
const COUNTER: usize = 0x08;
const CONTROL: usize = 0x18;
const STATUS: usize = 0x50;
const CLEAR: usize = 0x5C;
const ALARM: usize = 0x70;

/// In `CONTROL`: the alarm is on. In `STATUS` and `CLEAR`: the alarm has
/// come.
const ALARM_ON: u32 = 1 << 8;
const ALARM_CAME: u32 = 1;

/// The registers of the interrupt controller that make a line pending, and
/// that make it not pending.
const ISPR: *mut u32 = 0xE000_E200 as *mut u32;
const ICPR: *mut u32 = 0xE000_E280 as *mut u32;

/// The clock on a real-time clock.
#[derive(Clone, Copy)]
pub struct Rtc {
    /// Where the registers of the real-time clock are.
    base: usize,
    /// Its interrupt line.
    line: u32,
    /// Kernel time at the last reading of the counter.
    now: u64,
    /// The last reading of the counter, the other way up.
    count: u32,
    /// Where the alarm is, the other way up, and whether it is on.
    target: u32,
    on: bool,
    /// Whether the counter has been read since the kernel started.
    read: bool,
}

impl Mirror for Rtc {
    type Image = (usize, u32, u64, u32, u32, bool, bool);

    fn mirror(self) -> Self::Image {
        (
            !self.base,
            !self.line,
            !self.now,
            !self.count,
            !self.target,
            !self.on,
            !self.read,
        )
    }
}

impl Rtc {
    /// The clock on the real-time clock whose registers are at `base` and
    /// which interrupts on `line`, at time zero. Time begins at its first
    /// reading: until then the kernel has not started.
    pub const fn new(base: usize, line: u32) -> Self {
        Self {
            base,
            line,
            now: 0,
            count: 0,
            target: 0,
            on: false,
            read: false,
        }
    }

    fn register(&self, offset: usize) -> *mut u32 {
        self.base.wrapping_add(offset) as *mut u32
    }

    /// The counter, the other way up. It counts another clock than the
    /// processor's, so a reading may catch it changing: two that agree are
    /// taken.
    fn counter(&self) -> u32 {
        loop {
            // SAFETY: the board gives the clock the base address of a
            // real-time clock, whose registers the kernel may read, and
            // they are no memory.
            let (first, second) = unsafe {
                (
                    core::ptr::read_volatile(self.register(COUNTER)),
                    core::ptr::read_volatile(self.register(COUNTER)),
                )
            };
            if first == second {
                return !first;
            }
        }
    }

    /// Returns the current kernel time.
    // IMPLEMENTS: REQ-CLK-001
    pub fn now(&mut self) -> u64 {
        let current = self.counter();
        if self.read {
            let passed = advanced(self.count, current);
            self.now = self.now.saturating_add(u64::from(passed));
        }
        (self.count, self.read) = (current, true);
        self.now
    }

    /// Sets the alarm so that the clock interrupts at `wake_at`, or as late
    /// as it can if that is sooner, and takes the alarm that came as seen.
    ///
    /// The clock's line is pending when this returns exactly when the alarm
    /// is due. One that is not near is the real-time clock's: its flag and
    /// whatever the line still holds of an alarm that came before are
    /// cleared. One that is near or due is the kernel's: the real-time
    /// clock's alarm is off, the kernel waits for it, and makes the line
    /// pending itself. So an alarm is neither lost nor taken twice.
    // IMPLEMENTS: REQ-CLK-001
    pub fn set_alarm(&mut self, wake_at: Option<u64>) {
        let target = target(self.now, self.count, wake_at);
        let near = imminent(self.count, target, self.counter());
        let on = !near;
        if on != self.on || (on && target != self.target) {
            // SAFETY: as in `counter`. The alarm is written while it is
            // off; the other bits of the control register stay.
            unsafe {
                let control = core::ptr::read_volatile(self.register(CONTROL)) & !ALARM_ON;
                core::ptr::write_volatile(self.register(CONTROL), control);
                if on {
                    core::ptr::write_volatile(self.register(ALARM), !target);
                    core::ptr::write_volatile(self.register(CONTROL), control | ALARM_ON);
                }
            }
            (self.target, self.on) = (target, on);
        }
        if near {
            while !reached(self.count, target, self.counter()) {}
        }
        // SAFETY: as in `counter`. The flag, which holds the line up, is
        // cleared some cycles after it is told to be.
        unsafe {
            core::ptr::write_volatile(self.register(CLEAR), ALARM_CAME);
            while core::ptr::read_volatile(self.register(STATUS)) & ALARM_CAME != 0 {}
        }
        if let Some((register, bit)) = bit_of(self.line) {
            let pending = if near { ISPR } else { ICPR };
            // SAFETY: a register of the interrupt controller, which the
            // kernel may write; it makes the line of the clock pending, or
            // not.
            unsafe { core::ptr::write_volatile(pending.wrapping_add(register), bit) };
        }
    }

    /// The line on which the clock interrupts.
    pub fn line(&self) -> u32 {
        self.line
    }
}
