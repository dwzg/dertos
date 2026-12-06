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
}
