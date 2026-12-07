//! Fixed-priority scheduler.

use crate::task::{Task, TaskState};

/// Whether a task in `state` is one that is looked for: a runnable task if
/// `receiver` is `None`, and otherwise a task whose message that receiver
/// has not taken yet.
fn wanted(state: TaskState, receiver: Option<usize>) -> bool {
    match receiver {
        None => matches!(state, TaskState::Runnable),
        Some(tid) => match state {
            TaskState::Sending(to) => to == tid,
            _ => false,
        },
    }
}

/// Selects the most urgent of the runnable tasks if `receiver` is `None`,
/// and otherwise of the tasks that wait to send to that receiver: the one
/// with the smallest priority number, and among equals the one with the
/// lowest index. Returns `None` if there is none.
///
/// Proven in `proofs/DeRTOS/Proofs/Sched.lean`.
// IMPLEMENTS: REQ-KRN-001
pub fn most_urgent(tasks: &[Task], receiver: Option<usize>) -> Option<usize> {
    let mut best: Option<usize> = None;
    let mut i: usize = 0;
    while i < tasks.len() {
        if wanted(tasks[i].state, receiver) {
            match best {
                None => best = Some(i),
                Some(b) => {
                    if tasks[i].priority < tasks[b].priority {
                        best = Some(i);
                    }
                }
            }
        }
        i += 1;
    }
    best
}

/// Selects the task to run next.
///
/// Returns the index of the runnable task with the most urgent priority
/// (smallest number). Among tasks of equal priority the lowest index wins.
/// Returns `None` when no task is runnable, in which case the kernel idles.
///
/// Proven in `proofs/DeRTOS/Proofs/Sched.lean`.
// IMPLEMENTS: REQ-SCHED-001
// IMPLEMENTS: REQ-SCHED-002
// IMPLEMENTS: REQ-KRN-001
pub fn pick_next(tasks: &[Task]) -> Option<usize> {
    most_urgent(tasks, None)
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

    // TESTS: REQ-SCHED-002
    #[test]
    fn empty_table_idles() {
        assert_eq!(pick_next(&[]), None);
    }

    // TESTS: REQ-SCHED-002
    #[test]
    fn nothing_runnable_idles() {
        let tasks = [
            task(0, TaskState::Sleeping(10)),
            task(1, TaskState::Faulted),
        ];
        assert_eq!(pick_next(&tasks), None);
    }

    // TESTS: REQ-SCHED-001
    #[test]
    fn most_urgent_runnable_wins() {
        let tasks = [
            task(5, TaskState::Runnable),
            task(0, TaskState::Sleeping(10)),
            task(2, TaskState::Runnable),
            task(3, TaskState::Runnable),
        ];
        assert_eq!(pick_next(&tasks), Some(2));
    }

    // TESTS: REQ-SCHED-001
    #[test]
    fn equal_priority_lowest_index_wins() {
        let tasks = [
            task(4, TaskState::Faulted),
            task(4, TaskState::Runnable),
            task(4, TaskState::Runnable),
        ];
        assert_eq!(pick_next(&tasks), Some(1));
    }
}
