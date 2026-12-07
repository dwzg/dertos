//! A tickless clock on the core-local interruptor (CLINT).
//!
//! The CLINT has a free-running 64-bit counter, `mtime`, and a compare
//! register, `mtimecmp`; the machine timer interrupt is pending whenever
//! `mtime >= mtimecmp`. Kernel time is `mtime` itself, so nothing is lost
//! between reading the time and setting the alarm.

use dertos_kernel::Mirror;

const MTIMECMP: usize = 0x4000;
const MTIME: usize = 0xBFF8;

/// The CLINT clock.
#[derive(Clone, Copy)]
pub struct Clint {
    base: *mut u32,
}

/// The address of the CLINT, inverted.
impl Mirror for Clint {
    type Image = usize;

    fn mirror(self) -> usize {
        !self.base.addr()
    }
}

impl Clint {
    /// Creates the clock for the CLINT at address `base`.
    ///
    /// # Safety
    ///
    /// A CLINT must be at `base`, and nothing else may use its timer
    /// registers.
    pub const unsafe fn new(base: usize) -> Self {
        Self {
            base: base as *mut u32,
        }
    }

    /// Sets kernel time to zero. A board calls it when the kernel has
    /// started, so that kernel time does not count what the machine did
    /// before: how long that took is not the same on every machine.
    pub fn restart(&mut self) {
        // SAFETY: `new` guarantees that the two halves of `mtime` are
        // here. The low half is written first, so that it cannot carry
        // into the high half after that is written.
        unsafe {
            let mtime = self.base.byte_add(MTIME);
            mtime.write_volatile(0);
            mtime.add(1).write_volatile(0);
        }
    }

    /// Returns the current kernel time.
    pub fn now(&mut self) -> u64 {
        loop {
            // SAFETY: `new` guarantees that the two halves of `mtime` are
            // here. The high half is read twice to detect a carry out of
            // the low half between the reads.
            let (high, low, again) = unsafe {
                let mtime = self.base.byte_add(MTIME);
                (
                    mtime.add(1).read_volatile(),
                    mtime.read_volatile(),
                    mtime.add(1).read_volatile(),
                )
            };
            if high == again {
                return u64::from(high) << 32 | u64::from(low);
            }
        }
    }

    /// Makes the timer interrupt pending from `wake_at` on, or never if
    /// there is nothing to wake.
    // IMPLEMENTS: REQ-CLK-001
    pub fn set_alarm(&mut self, wake_at: Option<u64>) {
        let wake_at = wake_at.unwrap_or(u64::MAX);
        // SAFETY: `new` guarantees that the two halves of `mtimecmp` are
        // here. The kernel runs with interrupts off, so the moment when only
        // one half is written cannot raise a false alarm.
        unsafe {
            let mtimecmp = self.base.byte_add(MTIMECMP);
            mtimecmp.write_volatile(wake_at as u32);
            mtimecmp.add(1).write_volatile((wake_at >> 32) as u32);
        }
    }
}
