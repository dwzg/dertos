//! The SysTick registers. This is the part of the clock that only runs on
//! the processor; the arithmetic it relies on is in the parent module.

use dertos_kernel::Mirror;

use super::{elapsed, ticks_until};

const CSR: *mut u32 = 0xE000_E010 as *mut u32;
const RVR: *mut u32 = 0xE000_E014 as *mut u32;
const CVR: *mut u32 = 0xE000_E018 as *mut u32;

const CSR_ENABLE: u32 = 1;
const CSR_INTERRUPT: u32 = 1 << 1;
const CSR_PROCESSOR_CLOCK: u32 = 1 << 2;
const CSR_WRAPPED: u32 = 1 << 16;
const CSR_RUNNING: u32 = CSR_ENABLE | CSR_INTERRUPT | CSR_PROCESSOR_CLOCK;

/// The SysTick clock.
#[derive(Clone, Copy)]
pub struct SysTick {
    /// Kernel time when the counter was last started.
    now: u64,
    /// The number of ticks the counter was started to run for; zero
    /// while it is stopped.
    period: u32,
    /// What the control register holds while the counter runs: which
    /// clock it counts.
    running: u32,
}

impl Mirror for SysTick {
    type Image = (u64, u32, u32);

    fn mirror(self) -> Self::Image {
        (!self.now, !self.period, !self.running)
    }
}

impl Default for SysTick {
    fn default() -> Self {
        Self::new()
    }
}

impl SysTick {
    /// Creates the clock, stopped at time zero. It counts the clock of
    /// the processor.
    pub const fn new() -> Self {
        let (now, period, running) = (0, 0, CSR_RUNNING);
        Self {
            now,
            period,
            running,
        }
    }

    /// Creates the clock, stopped at time zero. It counts the reference
    /// clock that the chip gives the counter, for a processor whose own
    /// clock is too fast for 24 bits.
    pub const fn on_reference() -> Self {
        let (now, period, running) = (0, 0, CSR_ENABLE | CSR_INTERRUPT);
        Self {
            now,
            period,
            running,
        }
    }

    /// Stops the counter and returns the current kernel time.
    pub fn now(&mut self) -> u64 {
        // SAFETY: these are the SysTick registers, present on every
        // Cortex-M and accessible in privileged mode, in which the
        // kernel runs. Reading the status register clears the wrapped
        // flag, so it is read exactly once per period.
        let (status, current) = unsafe {
            let status = core::ptr::read_volatile(CSR);
            let current = core::ptr::read_volatile(CVR);
            core::ptr::write_volatile(CSR, self.running & CSR_PROCESSOR_CLOCK);
            (status, current)
        };
        let ticks = elapsed(self.period, current, status & CSR_WRAPPED != 0);
        self.now = self.now.saturating_add(u64::from(ticks));
        self.period = 0;
        self.now
    }

    /// Starts the counter so that it raises the SysTick exception at
    /// `wake_at`, or as late as it can if that is sooner.
    pub fn set_alarm(&mut self, wake_at: Option<u64>) {
        self.period = ticks_until(self.now, wake_at);
        // SAFETY: as in `now`. Writing the current-value register clears
        // it, so the counter starts from the new reload value.
        unsafe {
            core::ptr::write_volatile(RVR, self.period.saturating_sub(1));
            core::ptr::write_volatile(CVR, 0);
            core::ptr::write_volatile(CSR, self.running);
        }
    }
}
