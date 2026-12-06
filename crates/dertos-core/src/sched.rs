//! Fixed-priority scheduler.

use crate::task::{Task, TaskState};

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
    let mut best: Option<usize> = None;
    let mut i: usize = 0;
    while i < tasks.len() {
        if let TaskState::Runnable = tasks[i].state {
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

#[cfg(test)]
mod tests {
    use super::*;

    const fn task(priority: u8, state: TaskState) -> Task {
        Task { priority, state }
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
