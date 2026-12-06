//! A tickless clock on the SysTick timer.
//!
//! SysTick is a 24-bit down-counter present on every Cortex-M. It is used
//! here as a one-shot: on each kernel entry the clock adds the ticks that
//! have passed to a 64-bit time and restarts the counter so that it reaches
//! zero when the next wake-up is due. There is no periodic tick.
//!
//! Limits: the counter covers at most [`MAX_TICKS`] ticks, so the kernel is
//! entered at least that often even when nothing is due, and the few cycles
//! between reading and restarting the counter are not counted. This is good
//! enough for the QEMU boards; a low-power board uses a free-running timer
//! with a compare register instead.
//!
//! The arithmetic is in pure functions that are model-checked; the code that
//! touches the registers only reads and writes what they compute.

/// The longest interval the counter can time, in ticks.
pub const MAX_TICKS: u32 = 1 << 24;

/// The shortest interval the counter can time: a reload value of zero would
/// switch it off.
pub const MIN_TICKS: u32 = 2;

/// Returns the ticks that have passed since the counter was started to run
/// for `period` ticks, given its `current` value and whether it has
/// `wrapped`.
///
/// The counter starts at zero, loads `period - 1` on the first tick and
/// counts down. After `period` ticks it is back at zero, which sets the
/// wrapped flag, and the next tick starts the following period.
// IMPLEMENTS: REQ-CLK-001
pub fn elapsed(period: u32, current: u32, wrapped: bool) -> u32 {
    let into_period = if current == 0 {
        0
    } else {
        period.saturating_sub(current)
    };
    if wrapped {
        period.saturating_add(into_period)
    } else {
        into_period
    }
}

/// Returns how many ticks to run the counter for at time `now` so that it
/// reaches zero at `wake_at`: never later, except that an alarm in the past
/// or less than [`MIN_TICKS`] away fires after [`MIN_TICKS`]. With no
/// alarm, or one too far away, the result is [`MAX_TICKS`].
// IMPLEMENTS: REQ-CLK-001
pub fn ticks_until(now: u64, wake_at: Option<u64>) -> u32 {
    let Some(wake_at) = wake_at else {
        return MAX_TICKS;
    };
    match u32::try_from(wake_at.saturating_sub(now)) {
        Ok(ticks) if ticks < MIN_TICKS => MIN_TICKS,
        Ok(ticks) if ticks <= MAX_TICKS => ticks,
        _ => MAX_TICKS,
    }
}

#[cfg(target_arch = "arm")]
pub use clock::SysTick;

#[cfg(target_arch = "arm")]
mod clock {
    use super::{elapsed, ticks_until};

    const CSR: *mut u32 = 0xE000_E010 as *mut u32;
    const RVR: *mut u32 = 0xE000_E014 as *mut u32;
    const CVR: *mut u32 = 0xE000_E018 as *mut u32;

    const CSR_ENABLE: u32 = 1;
    const CSR_INTERRUPT: u32 = 1 << 1;
    const CSR_PROCESSOR_CLOCK: u32 = 1 << 2;
    const CSR_WRAPPED: u32 = 1 << 16;
    const CSR_STOPPED: u32 = CSR_PROCESSOR_CLOCK;
    const CSR_RUNNING: u32 = CSR_ENABLE | CSR_INTERRUPT | CSR_PROCESSOR_CLOCK;

    /// The SysTick clock.
    pub struct SysTick {
        /// Kernel time when the counter was last started.
        now: u64,
        /// The number of ticks the counter was started to run for; zero
        /// while it is stopped.
        period: u32,
    }

    impl Default for SysTick {
        fn default() -> Self {
            Self::new()
        }
    }

    impl SysTick {
        /// Creates the clock, stopped at time zero.
        pub const fn new() -> Self {
            Self { now: 0, period: 0 }
        }

        /// Stops the counter and returns the current kernel time.
        pub fn now(&mut self) -> u64 {
            // SAFETY: these are the SysTick registers, present on every
            // Cortex-M and accessible in privileged mode, in which the
            // kernel runs. Reading the status register clears the wrapped
            // flag, so it is read exactly once per period.
            let (status, current) = unsafe {
                let status = CSR.read_volatile();
                let current = CVR.read_volatile();
                CSR.write_volatile(CSR_STOPPED);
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
                RVR.write_volatile(self.period.saturating_sub(1));
                CVR.write_volatile(0);
                CSR.write_volatile(CSR_RUNNING);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // TESTS: REQ-CLK-001
    #[test]
    fn elapsed_counts_down_from_the_period() {
        assert_eq!(elapsed(1000, 0, false), 0);
        assert_eq!(elapsed(1000, 999, false), 1);
        assert_eq!(elapsed(1000, 400, false), 600);
        assert_eq!(elapsed(1000, 1, false), 999);
    }

    // TESTS: REQ-CLK-001
    #[test]
    fn elapsed_adds_a_full_period_after_a_wrap() {
        assert_eq!(elapsed(1000, 0, true), 1000);
        assert_eq!(elapsed(1000, 990, true), 1010);
    }

    // TESTS: REQ-CLK-001
    #[test]
    fn elapsed_is_zero_while_stopped() {
        assert_eq!(elapsed(0, 0, false), 0);
    }

    // TESTS: REQ-CLK-001
    #[test]
    fn alarm_is_never_late() {
        assert_eq!(ticks_until(100, Some(5100)), 5000);
        assert_eq!(
            ticks_until(100, Some(100 + u64::from(MAX_TICKS))),
            MAX_TICKS
        );
    }

    // TESTS: REQ-CLK-001
    #[test]
    fn far_or_absent_alarm_uses_the_longest_interval() {
        assert_eq!(ticks_until(100, None), MAX_TICKS);
        assert_eq!(ticks_until(100, Some(u64::MAX)), MAX_TICKS);
    }

    // TESTS: REQ-CLK-001
    #[test]
    fn past_alarm_fires_as_soon_as_possible() {
        assert_eq!(ticks_until(100, Some(50)), MIN_TICKS);
        assert_eq!(ticks_until(100, Some(101)), MIN_TICKS);
    }
}

/// Model-checked proofs (run with `cargo kani`).
#[cfg(kani)]
mod proofs {
    use super::*;

    // MODEL-CHECKS: REQ-CLK-001
    #[kani::proof]
    fn ticks_until_is_in_range_and_never_late() {
        let now: u64 = kani::any();
        let wake_at: Option<u64> = kani::any();
        let ticks = ticks_until(now, wake_at);

        // The counter can time this interval.
        assert!(MIN_TICKS <= ticks && ticks <= MAX_TICKS);

        if let Some(wake_at) = wake_at {
            let distance = wake_at.saturating_sub(now);
            if distance >= MIN_TICKS as u64 {
                // An alarm far enough ahead is never late, and is exact
                // when it is within reach of the counter.
                assert!(ticks as u64 <= distance);
                if distance <= MAX_TICKS as u64 {
                    assert!(ticks as u64 == distance);
                }
            } else {
                // Otherwise it fires as soon as the counter allows.
                assert!(ticks == MIN_TICKS);
            }
        }
    }

    // MODEL-CHECKS: REQ-CLK-001
    #[kani::proof]
    fn elapsed_is_bounded_and_monotonic() {
        let period: u32 = kani::any();
        let current: u32 = kani::any();
        kani::assume(MIN_TICKS <= period && period <= MAX_TICKS);
        kani::assume(current < period);

        let before = elapsed(period, current, false);
        let after = elapsed(period, current, true);

        // Within one period the count is the distance from the start, and
        // stays below the period.
        assert!(before == if current == 0 { 0 } else { period - current });
        assert!(before < period);
        // A wrap adds exactly one period; time never appears to go back.
        assert!(after == before + period);
    }
}
