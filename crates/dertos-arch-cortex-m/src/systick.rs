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
    let distance = u32::try_from(wake_at.saturating_sub(now));
    distance.map_or(MAX_TICKS, |ticks| ticks.clamp(MIN_TICKS, MAX_TICKS))
}

#[cfg(target_arch = "arm")]
mod clock;
#[cfg(target_arch = "arm")]
pub use clock::SysTick;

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
        let just_out_of_reach = 100 + u64::from(MAX_TICKS) + 1;
        assert_eq!(ticks_until(100, Some(just_out_of_reach)), MAX_TICKS);
    }

    // TESTS: REQ-CLK-001
    #[test]
    fn past_alarm_fires_as_soon_as_possible() {
        assert_eq!(ticks_until(100, Some(50)), MIN_TICKS);
        assert_eq!(ticks_until(100, Some(101)), MIN_TICKS);
        assert_eq!(ticks_until(100, Some(103)), 3);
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

    /// Whatever the registers hold, the count is computed without a fault,
    /// and a counter that is stopped, which the clock reads as a period of
    /// zero, has counted nothing.
    // MODEL-CHECKS: REQ-CLK-001
    #[kani::proof]
    fn elapsed_never_fails_and_is_zero_while_stopped() {
        let (period, current, wrapped): (u32, u32, bool) = kani::any();
        let ticks = elapsed(period, current, wrapped);
        if period == 0 {
            assert!(ticks == 0);
        }
    }
}
