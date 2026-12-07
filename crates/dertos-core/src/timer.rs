//! Tickless time keeping.
//!
//! There is no periodic tick. The shell programs a one-shot timer for the
//! time returned by [`next_deadline`] and calls [`wake_expired`] when it
//! fires, so the processor sleeps for as long as nothing is due.

use crate::task::{Task, TaskState};

/// The time from `from` to `to`: nothing if `to` is not later.
#[expect(
    clippy::implicit_saturating_sub,
    reason = "`u64::saturating_sub` would be one more function of the standard library whose model by Aeneas the proofs rest on"
)]
// IMPLEMENTS: REQ-KRN-001
pub fn span(from: u64, to: u64) -> u64 {
    if from < to { to - from } else { 0 }
}

/// The time at which a task in this state runs again by itself, if there is
/// one: the end of its sleep, or the time until which it waits for a
/// message.
///
/// Proven in `proofs/DeRTOS/Proofs/Timer.lean`.
// IMPLEMENTS: REQ-TIME-001
// IMPLEMENTS: REQ-KRN-001
pub fn wake_time(state: TaskState) -> Option<u64> {
    match state {
        TaskState::Sleeping(wake_at) => Some(wake_at),
        TaskState::Receiving(until) => until,
        _ => None,
    }
}

/// Returns the earliest wake-up time among all tasks that wait for a time, or
/// `None` when no task does.
///
/// The shell must not sleep past this time.
///
/// Proven in `proofs/DeRTOS/Proofs/Timer.lean`.
// IMPLEMENTS: REQ-TIME-001
// IMPLEMENTS: REQ-KRN-001
pub fn next_deadline(tasks: &[Task]) -> Option<u64> {
    let mut earliest: Option<u64> = None;
    let mut i: usize = 0;
    while i < tasks.len() {
        let state = tasks[i].state;
        if let Some(wake_at) = wake_time(state) {
            match earliest {
                None => earliest = Some(wake_at),
                Some(e) => {
                    if wake_at < e {
                        earliest = Some(wake_at);
                    }
                }
            }
        }
        i += 1;
    }
    earliest
}

/// Makes every task runnable that waits for a time which is at or before
/// `now`. All other tasks are left unchanged.
///
/// Proven in `proofs/DeRTOS/Proofs/Timer.lean`.
// IMPLEMENTS: REQ-TIME-002
// IMPLEMENTS: REQ-KRN-001
pub fn wake_expired(tasks: &mut [Task], now: u64) {
    let mut i: usize = 0;
    while i < tasks.len() {
        let state = tasks[i].state;
        if let Some(wake_at) = wake_time(state)
            && wake_at <= now
        {
            tasks[i].state = TaskState::Runnable;
        }
        i += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::OnFault;

    const fn task(priority: u8, state: TaskState) -> Task {
        Task {
            priority,
            on_fault: OnFault::Stop,
            depth: 0,
            budget: None,
            left: 0,
            until: 0,
            state,
            pending: 0,
        }
    }

    // TESTS: REQ-TIME-001
    #[test]
    fn no_sleepers_no_deadline() {
        let tasks = [task(0, TaskState::Runnable), task(1, TaskState::Faulted)];
        assert_eq!(next_deadline(&tasks), None);
        assert_eq!(next_deadline(&[]), None);
    }

    // TESTS: REQ-TIME-001
    #[test]
    fn earliest_deadline_is_reported() {
        let tasks = [
            task(0, TaskState::Sleeping(300)),
            task(1, TaskState::Runnable),
            task(2, TaskState::Sleeping(100)),
            task(3, TaskState::Sleeping(200)),
        ];
        assert_eq!(next_deadline(&tasks), Some(100));
    }

    // TESTS: REQ-TIME-002
    #[test]
    fn only_expired_sleepers_wake() {
        let mut tasks = [
            task(0, TaskState::Sleeping(100)),
            task(1, TaskState::Sleeping(101)),
            task(2, TaskState::Faulted),
            task(3, TaskState::Sleeping(5)),
        ];
        wake_expired(&mut tasks, 100);
        assert!(matches!(tasks[0].state, TaskState::Runnable));
        assert!(matches!(tasks[1].state, TaskState::Sleeping(101)));
        assert!(matches!(tasks[2].state, TaskState::Faulted));
        assert!(matches!(tasks[3].state, TaskState::Runnable));
        assert_eq!(next_deadline(&tasks), Some(101));
    }

    // TESTS: REQ-TIME-001
    // TESTS: REQ-TIME-002
    #[test]
    fn a_wait_for_a_message_until_a_time_is_a_deadline_too() {
        let mut tasks = [
            task(0, TaskState::Sleeping(300)),
            task(1, TaskState::Receiving(None)),
            task(2, TaskState::Receiving(Some(100))),
            task(3, TaskState::Receiving(Some(101))),
        ];
        assert_eq!(next_deadline(&tasks), Some(100));
        wake_expired(&mut tasks, 100);
        assert!(matches!(tasks[0].state, TaskState::Sleeping(300)));
        assert!(matches!(tasks[1].state, TaskState::Receiving(None)));
        assert!(matches!(tasks[2].state, TaskState::Runnable));
        assert!(matches!(tasks[3].state, TaskState::Receiving(Some(101))));
        assert_eq!(next_deadline(&tasks), Some(101));
        assert_eq!(next_deadline(&tasks[1..2]), None);
    }
}
