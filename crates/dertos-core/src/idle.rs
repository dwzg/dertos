//! What the processor does while no task runs.
//!
//! A machine can sleep in several states: the deeper, the less energy it
//! uses and the longer it takes to wake. The sleep table lists them from
//! the lightest. Depth `k` is the state of entry `k - 1`; depth 0 is no
//! sleep state but plain waiting, from which the processor wakes at once.
//! [`rest`] chooses the deepest that the tasks allow and from which the
//! processor is awake again at the next wake-up time.

use crate::config::{Interrupt, SleepState};
use crate::task::{Task, TaskState};

/// The depth that the tasks which wait for a message allow: that of the
/// one that allows least, and `deepest` if none waits.
fn bound(tasks: &[Task], deepest: usize) -> usize {
    let mut least = deepest;
    let mut i: usize = 0;
    while i < tasks.len() {
        let entry = tasks[i];
        if let TaskState::Receiving = entry.state
            && entry.depth < least
        {
            least = entry.depth;
        }
        i += 1;
    }
    least
}

/// Whether waking takes less than the time `spare` that is left. `None` is
/// all the time there is.
fn in_time(wake: u64, spare: Option<u64>) -> bool {
    match spare {
        None => true,
        Some(left) => wake < left,
    }
}

/// The greatest depth up to `bound` from which the processor wakes in
/// time, and how long waking from it takes. Depth 0 if there is no such
/// sleep state.
fn deepest(sleeps: &[SleepState], bound: usize, spare: Option<u64>) -> (usize, u64) {
    let mut depth: usize = 0;
    let mut wake: u64 = 0;
    let mut i: usize = 0;
    while i < sleeps.len() {
        let state = sleeps[i];
        if i < bound && in_time(state.wake, spare) {
            depth = i + 1;
            wake = state.wake;
        }
        i += 1;
    }
    (depth, wake)
}

/// Whether task `tid` exists and waits for a message.
fn receiving(tasks: &[Task], tid: usize) -> bool {
    if tid < tasks.len() {
        matches!(tasks[tid].state, TaskState::Receiving)
    } else {
        false
    }
}

/// Whether a device can make a task runnable: a task that waits for a
/// message has an interrupt.
fn expected(tasks: &[Task], interrupts: &[Interrupt]) -> bool {
    let mut found = false;
    let mut i: usize = 0;
    while i < interrupts.len() {
        let owner = interrupts[i].owner;
        if receiving(tasks, owner) {
            found = true;
        }
        i += 1;
    }
    found
}

/// What the processor does at time `now` while no task runs, and the time
/// to set the timer for. `due` is the earliest wake-up time of the tasks.
///
/// The processor sleeps as deep as it may: no deeper than any task that
/// waits for a message allows, and only in a state from which it wakes in
/// less than the time that is left until `due`. The timer is set that much
/// earlier, so that the processor is awake when `due` has come. The depth
/// is `None` if nothing can make a task runnable again: no task waits for
/// a time, and none for a message that an interrupt of its own can bring.
///
/// Proven in `proofs/DeRTOS/Proofs/Idle.lean`.
// IMPLEMENTS: REQ-SLP-001
// IMPLEMENTS: REQ-SLP-002
// IMPLEMENTS: REQ-SLP-003
// IMPLEMENTS: REQ-KRN-001
pub fn rest(
    tasks: &[Task],
    interrupts: &[Interrupt],
    sleeps: &[SleepState],
    due: Option<u64>,
    now: u64,
) -> (Option<usize>, Option<u64>) {
    match due {
        Some(at) => {
            #[expect(
                clippy::implicit_saturating_sub,
                reason = "`u64::saturating_sub` would be one more function of the standard library whose model by Aeneas the proofs rest on"
            )]
            let spare = if now < at { at - now } else { 0 };
            let (depth, wake) = deepest(sleeps, bound(tasks, sleeps.len()), Some(spare));
            (Some(depth), Some(at - wake))
        }
        None => {
            if expected(tasks, interrupts) {
                let (depth, _) = deepest(sleeps, bound(tasks, sleeps.len()), None);
                (Some(depth), None)
            } else {
                (None, None)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::OnFault;

    /// Waking takes 2 ticks from the first sleep state, 10 from the second
    /// and 50 from the third.
    const SLEEPS: [SleepState; 3] = [
        SleepState { wake: 2 },
        SleepState { wake: 10 },
        SleepState { wake: 50 },
    ];

    /// Line 4 belongs to task 0.
    const INTERRUPTS: [Interrupt; 1] = [Interrupt {
        line: 4,
        owner: 0,
        bits: 1,
    }];

    const fn task(depth: usize, state: TaskState) -> Task {
        Task {
            priority: 0,
            on_fault: OnFault::Stop,
            depth,
            state,
            pending: 0,
        }
    }

    // TESTS: REQ-SLP-001
    // TESTS: REQ-SLP-002
    #[test]
    fn the_deepest_sleep_that_ends_before_the_wake_up_time_is_chosen() {
        let tasks = [task(0, TaskState::Sleeping(1000))];
        // All the time in the world: the deepest state, and the timer
        // earlier by the time that waking from it takes.
        assert_eq!(
            rest(&tasks, &[], &SLEEPS, Some(1000), 0),
            (Some(3), Some(950))
        );
        // Waking must take less than what is left: 50 ticks are too long
        // for 50, and 10 are not.
        assert_eq!(
            rest(&tasks, &[], &SLEEPS, Some(1000), 950),
            (Some(2), Some(990))
        );
        assert_eq!(
            rest(&tasks, &[], &SLEEPS, Some(1000), 990),
            (Some(1), Some(998))
        );
        assert_eq!(
            rest(&tasks, &[], &SLEEPS, Some(1000), 998),
            (Some(0), Some(1000))
        );
        // Late already: no sleep state, and the timer for the time itself.
        assert_eq!(
            rest(&tasks, &[], &SLEEPS, Some(1000), 2000),
            (Some(0), Some(1000))
        );
    }

    // TESTS: REQ-SLP-001
    #[test]
    fn a_task_that_waits_for_a_message_limits_the_sleep() {
        // The task that sleeps would allow no sleep state, but does not
        // wait for a message; of the two that do, the stricter counts.
        let tasks = [
            task(2, TaskState::Receiving),
            task(0, TaskState::Sleeping(1000)),
            task(1, TaskState::Receiving),
            task(0, TaskState::Faulted),
            task(0, TaskState::Awaiting(0)),
        ];
        assert_eq!(
            rest(&tasks, &[], &SLEEPS, Some(1000), 0),
            (Some(1), Some(998))
        );
        let tasks = [task(2, TaskState::Receiving), task(7, TaskState::Receiving)];
        assert_eq!(rest(&tasks, &INTERRUPTS, &SLEEPS, None, 0), (Some(2), None));
        let tasks = [task(0, TaskState::Receiving)];
        assert_eq!(rest(&tasks, &INTERRUPTS, &SLEEPS, None, 0), (Some(0), None));
    }

    // TESTS: REQ-SLP-001
    #[test]
    fn a_machine_without_sleep_states_waits() {
        let tasks = [task(9, TaskState::Sleeping(1000))];
        assert_eq!(rest(&tasks, &[], &[], Some(1000), 0), (Some(0), Some(1000)));
    }

    // TESTS: REQ-SLP-003
    #[test]
    fn nothing_can_run_again_unless_a_task_waits_for_a_time_or_for_its_device() {
        // Task 0 has an interrupt and waits for a message: no timer, and
        // as deep as it allows.
        let waits = [task(9, TaskState::Receiving), task(0, TaskState::Faulted)];
        assert_eq!(rest(&waits, &INTERRUPTS, &SLEEPS, None, 0), (Some(3), None));
        // Without the interrupt nothing brings it a message.
        assert_eq!(rest(&waits, &[], &SLEEPS, None, 0), (None, None));
        // Task 1 waits, but the interrupt is that of task 0, and the task
        // that waits for task 1 depends on it.
        let other = [
            task(9, TaskState::Faulted),
            task(9, TaskState::Receiving),
            task(9, TaskState::Sending(1)),
        ];
        assert_eq!(rest(&other, &INTERRUPTS, &SLEEPS, None, 0), (None, None));
        // An interrupt of a task that does not exist counts for nothing.
        let nobody = [Interrupt {
            line: 4,
            owner: 3,
            bits: 1,
        }];
        assert_eq!(rest(&other, &nobody, &SLEEPS, None, 0), (None, None));
        assert_eq!(rest(&[], &INTERRUPTS, &SLEEPS, None, 0), (None, None));
    }
}
