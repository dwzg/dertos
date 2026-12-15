//! A tickless clock on the real-time clock (RTC) of an STM32 in binary
//! mode: a counter of 32 bits that counts the board's crystal, runs on in
//! the chip's Stop modes, where the processor's SysTick stops, and wakes
//! the chip with its alarm (ADR 0036).
//!
//! The counter runs freely, down from all ones and over again; it is never
//! stopped or restarted, and the clock reads it the other way up. At each
//! kernel entry the clock adds the ticks that have passed since the last
//! reading to a 64-bit time, and sets the alarm to the next wake-up. Two
//! readings are never more than a wrap apart, because the alarm is never
//! set more than [`LONGEST`] ticks ahead: with nothing to wake, the kernel
//! is entered that often for nothing. At 32 768 Hz that is 18 hours.
//!
//! A new alarm takes effect a little after it is written, and the chip
//! has no flag that says when. So an alarm that is due, or at most
//! [`SETTLE`] ticks away, is the kernel's: the real-time clock's alarm is
//! turned off, and the kernel waits for the time and makes the clock's
//! line pending itself. It comes neither late nor early, and not twice.
//!
//! The arithmetic is in pure functions that are model-checked; the code that
//! touches the registers only reads and writes what they compute.

/// The farthest ahead that an alarm is set, in ticks: half a wrap of the
/// counter, which leaves the other half for the entry that the alarm
/// causes to read it.
pub const LONGEST: u32 = 1 << 31;

/// The ticks within which an alarm is waited for rather than set: more
/// than a new alarm takes to take effect.
pub const SETTLE: u32 = 4;

/// The ticks that have passed from a reading `last` of the counter to a
/// reading `current`, the counter having wrapped at most once.
// IMPLEMENTS: REQ-CLK-001
pub fn advanced(last: u32, current: u32) -> u32 {
    current.wrapping_sub(last)
}

/// Where the alarm is set at time `now`, at which the counter read
/// `count`, so that it comes at `wake_at`: never later, and at most
/// [`LONGEST`] ticks ahead. An alarm that is due is set at `count`.
// IMPLEMENTS: REQ-CLK-001
pub fn target(now: u64, count: u32, wake_at: Option<u64>) -> u32 {
    let ahead = wake_at.map_or(LONGEST, |wake_at| {
        let distance = u32::try_from(wake_at.saturating_sub(now));
        distance.map_or(LONGEST, |distance| distance.min(LONGEST))
    });
    count.wrapping_add(ahead)
}

/// Whether the counter, reading `current`, has reached `target`, which was
/// set when it read `count`.
// IMPLEMENTS: REQ-CLK-001
pub fn reached(count: u32, target: u32, current: u32) -> bool {
    current.wrapping_sub(count) >= target.wrapping_sub(count)
}

/// Whether the alarm at `target` is waited for in the kernel: the counter,
/// reading `current`, has reached it or is at most [`SETTLE`] ticks from
/// it.
// IMPLEMENTS: REQ-CLK-001
pub fn imminent(count: u32, target: u32, current: u32) -> bool {
    reached(count, target, current) || target.wrapping_sub(current) <= SETTLE
}

#[cfg(target_arch = "arm")]
mod clock;
#[cfg(target_arch = "arm")]
pub use clock::Rtc;

#[cfg(test)]
mod tests {
    use super::*;

    // TESTS: REQ-CLK-001
    #[test]
    fn the_counter_advances_across_its_top() {
        assert_eq!(advanced(10, 30), 20);
        assert_eq!(advanced(0xFFFF_FFF0, 0x10), 0x20);
        assert_eq!(advanced(7, 7), 0);
    }

    // TESTS: REQ-CLK-001
    #[test]
    fn the_alarm_is_exact_within_reach() {
        assert_eq!(target(1_000, 0xFFFF_FFF0, Some(1_020)), 4);
        let far = 1_000 + u64::from(LONGEST);
        assert_eq!(target(1_000, 5, Some(far)), 5 + LONGEST);
    }

    // TESTS: REQ-CLK-001
    #[test]
    fn a_far_or_absent_alarm_is_set_the_longest_ahead() {
        assert_eq!(target(1_000, 5, None), 5 + LONGEST);
        let too_far = 1_001 + u64::from(LONGEST);
        assert_eq!(target(1_000, 5, Some(too_far)), 5 + LONGEST);
        assert_eq!(target(1_000, 5, Some(u64::MAX)), 5 + LONGEST);
    }

    // TESTS: REQ-CLK-001
    #[test]
    fn a_due_alarm_is_set_where_the_counter_is() {
        assert_eq!(target(1_000, 9, Some(1_000)), 9);
        assert_eq!(target(1_000, 9, Some(400)), 9);
        assert!(reached(9, 9, 9));
    }

    // TESTS: REQ-CLK-001
    #[test]
    fn a_target_is_reached_when_the_counter_gets_there() {
        assert!(!reached(0xFFFF_FFF0, 4, 0xFFFF_FFFF));
        assert!(!reached(0xFFFF_FFF0, 4, 3));
        assert!(reached(0xFFFF_FFF0, 4, 4));
        assert!(reached(0xFFFF_FFF0, 4, 0x10));
    }

    // TESTS: REQ-CLK-001
    #[test]
    fn a_near_alarm_is_waited_for() {
        assert!(imminent(0, 100, 96));
        assert!(!imminent(0, 100, 95));
        assert!(imminent(0, 100, 100));
        assert!(imminent(0, 100, 120));
        assert!(!imminent(0, 100, 0));
    }
}

/// Model-checked proofs (run with `cargo kani`).
#[cfg(kani)]
mod proofs {
    use super::*;

    /// The alarm is never later than the wake-up, exact when the wake-up
    /// is within reach, and never more than [`LONGEST`] ahead.
    // MODEL-CHECKS: REQ-CLK-001
    #[kani::proof]
    fn the_alarm_is_never_late_and_never_far() {
        let (now, count, wake_at): (u64, u32, Option<u64>) = kani::any();
        let ahead = target(now, count, wake_at).wrapping_sub(count);
        assert!(ahead <= LONGEST);
        match wake_at {
            Some(wake_at) if wake_at.saturating_sub(now) <= u64::from(LONGEST) => {
                assert!(u64::from(ahead) == wake_at.saturating_sub(now));
            }
            _ => assert!(ahead == LONGEST),
        }
    }

    /// Readings less than a wrap apart give the ticks between them; a
    /// target is reached exactly when the counter has come as far, and is
    /// waited for exactly when it is reached or at most [`SETTLE`] ticks
    /// ahead.
    // MODEL-CHECKS: REQ-CLK-001
    #[kani::proof]
    fn counting_and_reaching_agree_with_the_distance() {
        let (count, passed, ahead): (u32, u32, u32) = kani::any();
        let (current, target) = (count.wrapping_add(passed), count.wrapping_add(ahead));
        assert!(advanced(count, current) == passed);
        assert!(reached(count, target, current) == (passed >= ahead));
        let near = passed < ahead && ahead - passed <= SETTLE;
        assert!(imminent(count, target, current) == (passed >= ahead || near));
    }

    /// From the decided wake-up to the alarm: the alarm set at `now`, when
    /// the counter read `count`, is reached `passed` ticks later exactly
    /// when the time has come to the wake-up, or to [`LONGEST`] ticks after
    /// `now` if that is sooner. Never later, and never earlier.
    // MODEL-CHECKS: REQ-CLK-001
    #[kani::proof]
    fn the_alarm_is_reached_exactly_at_the_wake_up() {
        let (now, count, wake_at, passed): (u64, u32, Option<u64>, u32) = kani::any();
        let latest = u128::from(now) + u128::from(LONGEST);
        let when = wake_at.map_or(latest, |wake_at| u128::from(wake_at).min(latest));
        let current = count.wrapping_add(passed);
        let reached = reached(count, target(now, count, wake_at), current);
        assert!(reached == (u128::from(now) + u128::from(passed) >= when));
    }
}
