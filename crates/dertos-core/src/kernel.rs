//! The kernel as a state machine: an event goes in, a decision comes out.
//!
//! Every entry into the kernel, whether a system call, a fault or the timer,
//! is one call to [`step`]. The shell then does what the returned
//! [`Decision`] says and nothing else.

use crate::sched::pick_next;
use crate::task::{Task, TaskState};
use crate::timer::{next_deadline, wake_expired};

/// System call number: sleep until the time given as argument.
pub const SYS_SLEEP_UNTIL: u32 = 0;

/// Something the kernel must react to.
///
/// An event that names a task comes from that task, and only a runnable task
/// can cause one. [`step`] ignores an event that names any other task.
pub enum Event {
    /// A task asks to sleep until kernel time reaches `wake_at`.
    Sleep {
        /// The task that made the request.
        tid: usize,
        /// When to make it runnable again.
        wake_at: u64,
    },
    /// A task faulted or made an invalid request.
    Fault {
        /// The task at fault.
        tid: usize,
    },
    /// The timer fired.
    Timer,
}

/// What the shell must do after an event.
pub struct Decision {
    /// The task to run, or `None` to idle.
    pub run: Option<usize>,
    /// The time by which the kernel must be entered again with
    /// [`Event::Timer`], or `None` if no task is waiting for time to pass.
    pub wake_at: Option<u64>,
}

/// Turns a system call made by task `tid` into an event.
///
/// An unknown system call number is a fault of the calling task.
///
/// Proven in `proofs/DeRTOS/Proofs/Kernel.lean`.
// IMPLEMENTS: REQ-SYS-001
// IMPLEMENTS: REQ-KRN-001
pub fn syscall(tid: usize, number: u32, argument: u64) -> Event {
    if number == SYS_SLEEP_UNTIL {
        Event::Sleep {
            tid,
            wake_at: argument,
        }
    } else {
        Event::Fault { tid }
    }
}

/// Handles one event at kernel time `now`.
///
/// Applies the event to the task table, wakes every sleeper whose time has
/// come, and decides which task runs next and when the timer must fire.
///
/// Proven in `proofs/DeRTOS/Proofs/Kernel.lean`.
// IMPLEMENTS: REQ-KRN-002
// IMPLEMENTS: REQ-FLT-001
// IMPLEMENTS: REQ-KRN-001
pub fn step(tasks: &mut [Task], event: Event, now: u64) -> Decision {
    match event {
        Event::Sleep { tid, wake_at } => set_state(tasks, tid, TaskState::Sleeping(wake_at)),
        Event::Fault { tid } => set_state(tasks, tid, TaskState::Faulted),
        Event::Timer => {}
    }
    wake_expired(tasks, now);
    Decision {
        run: pick_next(tasks),
        wake_at: next_deadline(tasks),
    }
}

/// Whether no task sleeps until a time before `last`.
fn settled(tasks: &[Task], last: u64) -> bool {
    let mut ok = true;
    let mut i: usize = 0;
    while i < tasks.len() {
        let state = tasks[i].state;
        match state {
            TaskState::Runnable => {}
            TaskState::Sleeping(wake_at) => {
                if wake_at < last {
                    ok = false;
                }
            }
            TaskState::Faulted => {}
        }
        i += 1;
    }
    ok
}

/// Whether the kernel can have left its state like this: `current` is the
/// task that the scheduler selects from `tasks`, and no task sleeps until a
/// time before `last`, the time of the last entry.
///
/// [`step`] leaves the state so, every time. The shell checks it at the next
/// entry: a state that is not so has been changed by something else, such
/// as a fault of the hardware.
///
/// Proven in `proofs/DeRTOS/Proofs/Kernel.lean`.
// IMPLEMENTS: REQ-KRN-003
// IMPLEMENTS: REQ-KRN-001
pub fn consistent(tasks: &[Task], current: Option<usize>, last: u64) -> bool {
    let settled = settled(tasks, last);
    match pick_next(tasks) {
        Some(next) => match current {
            Some(tid) => settled && tid == next,
            None => false,
        },
        None => match current {
            Some(_) => false,
            None => settled,
        },
    }
}

/// Changes the state of task `tid` at its own request.
///
/// Only a runnable task can make a request, so a request in the name of a
/// task that sleeps, has faulted or is outside the table is ignored. This is
/// what keeps a faulted task from ever running again.
fn set_state(tasks: &mut [Task], tid: usize, state: TaskState) {
    if tid < tasks.len() {
        let current = tasks[tid].state;
        if let TaskState::Runnable = current {
            tasks[tid].state = state;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn table() -> [Task; 2] {
        [
            Task {
                priority: 0,
                state: TaskState::Runnable,
            },
            Task {
                priority: 1,
                state: TaskState::Runnable,
            },
        ]
    }

    // TESTS: REQ-SYS-001
    #[test]
    fn sleep_call_becomes_sleep_event() {
        let event = syscall(1, SYS_SLEEP_UNTIL, 500);
        assert!(matches!(
            event,
            Event::Sleep {
                tid: 1,
                wake_at: 500
            }
        ));
    }

    // TESTS: REQ-SYS-001
    #[test]
    fn unknown_call_is_a_fault() {
        assert!(matches!(syscall(1, 99, 0), Event::Fault { tid: 1 }));
    }

    // TESTS: REQ-KRN-002
    #[test]
    fn sleeping_hands_over_to_the_next_task() {
        let mut tasks = table();
        let decision = step(
            &mut tasks,
            Event::Sleep {
                tid: 0,
                wake_at: 100,
            },
            10,
        );
        assert_eq!(decision.run, Some(1));
        assert_eq!(decision.wake_at, Some(100));
    }

    // TESTS: REQ-KRN-002
    #[test]
    fn timer_wakes_and_preempts() {
        let mut tasks = table();
        step(
            &mut tasks,
            Event::Sleep {
                tid: 0,
                wake_at: 100,
            },
            10,
        );
        let decision = step(&mut tasks, Event::Timer, 100);
        assert_eq!(decision.run, Some(0));
        assert_eq!(decision.wake_at, None);
    }

    // TESTS: REQ-KRN-002
    #[test]
    fn sleeping_until_the_past_keeps_running() {
        let mut tasks = table();
        let decision = step(&mut tasks, Event::Sleep { tid: 0, wake_at: 5 }, 10);
        assert_eq!(decision.run, Some(0));
    }

    // TESTS: REQ-KRN-002
    #[test]
    fn everyone_faulted_means_idle_forever() {
        let mut tasks = table();
        step(&mut tasks, Event::Fault { tid: 0 }, 0);
        let decision = step(&mut tasks, Event::Fault { tid: 1 }, 0);
        assert_eq!(decision.run, None);
        assert_eq!(decision.wake_at, None);
    }

    // TESTS: REQ-FLT-001
    #[test]
    fn a_faulted_task_cannot_be_revived() {
        let mut tasks = table();
        step(&mut tasks, Event::Fault { tid: 0 }, 0);
        // A request in its name, even one that is due at once, is ignored.
        let decision = step(&mut tasks, Event::Sleep { tid: 0, wake_at: 5 }, 10);
        assert!(matches!(tasks[0].state, TaskState::Faulted));
        assert_eq!(decision.run, Some(1));
        assert_eq!(decision.wake_at, None);
    }

    // TESTS: REQ-KRN-002
    #[test]
    fn event_in_the_name_of_a_sleeping_task_is_ignored() {
        let mut tasks = table();
        step(
            &mut tasks,
            Event::Sleep {
                tid: 0,
                wake_at: 100,
            },
            10,
        );
        step(&mut tasks, Event::Fault { tid: 0 }, 20);
        let decision = step(&mut tasks, Event::Timer, 100);
        assert_eq!(decision.run, Some(0));
    }

    // TESTS: REQ-KRN-002
    #[test]
    fn event_from_unknown_task_changes_nothing() {
        let mut tasks = table();
        let decision = step(&mut tasks, Event::Fault { tid: 7 }, 0);
        assert_eq!(decision.run, Some(0));
        // The first identifier past the end of the table.
        let just_outside = tasks.len();
        let decision = step(&mut tasks, Event::Fault { tid: just_outside }, 0);
        assert_eq!(decision.run, Some(0));
    }

    // TESTS: REQ-KRN-003
    #[test]
    fn a_step_leaves_a_consistent_state() {
        let mut tasks = table();
        assert!(!consistent(&tasks, None, 0));
        let first = step(&mut tasks, Event::Timer, 5);
        assert!(consistent(&tasks, first.run, 5));
        let second = step(&mut tasks, syscall(0, SYS_SLEEP_UNTIL, 9), 6);
        assert!(consistent(&tasks, second.run, 6));
        let third = step(&mut tasks, Event::Fault { tid: 1 }, 7);
        assert!(consistent(&tasks, third.run, 7));
        assert!(third.run.is_none());
    }

    // TESTS: REQ-KRN-003
    #[test]
    fn a_state_that_no_step_leaves_is_not_consistent() {
        let sleeping = |wake_at| Task {
            priority: 0,
            state: TaskState::Sleeping(wake_at),
        };
        let runnable = Task {
            priority: 1,
            state: TaskState::Runnable,
        };
        // Task 1 runs while task 0 sleeps until 9, last seen at time 6.
        let tasks = [sleeping(9), runnable];
        assert!(consistent(&tasks, Some(1), 6));
        assert!(consistent(&tasks, Some(1), 9));
        // Another task runs, or none, or one that does not exist.
        assert!(!consistent(&tasks, Some(0), 6));
        assert!(!consistent(&tasks, None, 6));
        assert!(!consistent(&tasks, Some(2), 6));
        // A task sleeps until a time that had passed at the last entry.
        assert!(!consistent(&tasks, Some(1), 10));
        assert!(!consistent(&[sleeping(5), runnable], Some(1), 6));
        // Nothing runs although a task could.
        assert!(consistent(&[sleeping(9), sleeping(7)], None, 6));
        assert!(!consistent(&[sleeping(9), sleeping(5)], None, 6));
        assert!(!consistent(&[sleeping(9), sleeping(7)], Some(0), 6));
        assert!(consistent(&[], None, 6));
        assert!(!consistent(&[], Some(0), 6));
    }
}
