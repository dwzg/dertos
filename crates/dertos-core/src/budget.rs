//! Time budgets.
//!
//! A task may have a budget: so many ticks of processor time in every
//! period of so many ticks. At every entry the kernel charges the task that
//! ran for the time since the last entry, and it has itself entered again
//! no later than when the task that runs has nothing left, or its period
//! ends. A task that still runs when it has nothing left has faulted.
//!
//! A period begins when the task runs for the first time after the period
//! before has ended.

use crate::config::Budget;
use crate::task::Task;
use crate::timer::span;

/// The last time there is. Written out, so that the proofs do not rest on
/// what the standard library calls it.
const LAST: u64 = 0xFFFF_FFFF_FFFF_FFFF;

/// The time `length` after `time`, or the last time there is.
fn after(time: u64, length: u64) -> u64 {
    if length <= LAST - time {
        time + length
    } else {
        LAST
    }
}

/// What the task `entry`, which is allowed `allowed`, has at `time`: how
/// much it may still use, and until when. If its period is over, a new one
/// begins at `time`, with the whole budget.
fn account(entry: Task, allowed: Budget, time: u64) -> (u64, u64) {
    if entry.until <= time {
        (allowed.ticks, after(time, allowed.period))
    } else {
        (entry.left, entry.until)
    }
}

/// Charges task `ran`, if it has a budget, for having run from `last` to
/// `now`. No other task changes.
///
/// Proven in `proofs/DeRTOS/Proofs/Budget.lean`.
// IMPLEMENTS: REQ-BUD-001
// IMPLEMENTS: REQ-KRN-001
pub fn charge(tasks: &mut [Task], ran: Option<usize>, last: u64, now: u64) {
    if let Some(tid) = ran
        && tid < tasks.len()
    {
        let entry = tasks[tid];
        if let Some(allowed) = entry.budget {
            let (had, until) = account(entry, allowed, last);
            tasks[tid].left = span(span(last, now), had);
            tasks[tid].until = until;
        }
    }
}

/// Whether task `tid` has a budget and nothing left of it.
///
/// Proven in `proofs/DeRTOS/Proofs/Budget.lean`.
// IMPLEMENTS: REQ-BUD-002
// IMPLEMENTS: REQ-KRN-001
pub fn overdrawn(tasks: &[Task], tid: usize) -> bool {
    if tid < tasks.len() {
        let entry = tasks[tid];
        match entry.budget {
            Some(_) => entry.left == 0,
            None => false,
        }
    } else {
        false
    }
}

/// The time by which the kernel must be entered again if task `tid` runs
/// from `now` on: when the task has nothing left, or when its period ends,
/// whichever is first. `None` if the task has no budget.
///
/// Proven in `proofs/DeRTOS/Proofs/Budget.lean`.
// IMPLEMENTS: REQ-BUD-003
// IMPLEMENTS: REQ-KRN-001
pub fn expiry(tasks: &[Task], tid: usize, now: u64) -> Option<u64> {
    if tid < tasks.len() {
        let entry = tasks[tid];
        match entry.budget {
            Some(allowed) => {
                let (left, until) = account(entry, allowed, now);
                let spent = after(now, left);
                Some(if spent < until { spent } else { until })
            }
            None => None,
        }
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::OnFault;
    use crate::task::TaskState;

    const BUDGET: Budget = Budget {
        ticks: 30,
        period: 100,
    };

    fn task(budget: Option<Budget>, left: u64, until: u64) -> Task {
        Task {
            priority: 0,
            on_fault: OnFault::Stop,
            depth: 0,
            budget,
            left,
            until,
            state: TaskState::Runnable,
            pending: 0,
        }
    }

    fn account_of(task: Task) -> (u64, u64) {
        (task.left, task.until)
    }

    // TESTS: REQ-BUD-001
    #[test]
    fn a_task_is_charged_for_the_time_that_it_ran() {
        let mut tasks = [task(Some(BUDGET), 30, 100), task(Some(BUDGET), 30, 100)];
        charge(&mut tasks, Some(0), 10, 25);
        assert_eq!(account_of(tasks[0]), (15, 100));
        assert_eq!(account_of(tasks[1]), (30, 100));
        // More than it had leaves nothing.
        charge(&mut tasks, Some(0), 25, 60);
        assert_eq!(account_of(tasks[0]), (0, 100));
        // Time that does not pass costs nothing.
        charge(&mut tasks, Some(1), 60, 60);
        charge(&mut tasks, Some(1), 60, 50);
        assert_eq!(account_of(tasks[1]), (30, 100));
    }

    // TESTS: REQ-BUD-001
    #[test]
    fn a_new_period_begins_when_the_task_runs_after_the_old_one_has_ended() {
        let mut tasks = [task(Some(BUDGET), 0, 100)];
        // It began to run at 99, before the period ended.
        charge(&mut tasks, Some(0), 99, 100);
        assert_eq!(account_of(tasks[0]), (0, 100));
        // It began to run at 130: the period is from then.
        charge(&mut tasks, Some(0), 130, 140);
        assert_eq!(account_of(tasks[0]), (20, 230));
        // A period that would end after the last time there is ends then.
        let mut tasks = [task(Some(BUDGET), 0, 0)];
        charge(&mut tasks, Some(0), u64::MAX - 5, u64::MAX - 1);
        assert_eq!(account_of(tasks[0]), (26, u64::MAX));
        // A long period that begins late ends when it ends, if that is
        // not after the last time there is.
        let long = Budget {
            ticks: 30,
            period: 1 << 40,
        };
        let mut tasks = [task(Some(long), 0, 0)];
        charge(&mut tasks, Some(0), 1 << 40, 1 << 40);
        assert_eq!(account_of(tasks[0]), (30, 1 << 41));
    }

    // TESTS: REQ-BUD-001
    #[test]
    fn nobody_is_charged_without_a_budget_or_when_no_task_ran() {
        let mut tasks = [task(None, 7, 9), task(Some(BUDGET), 7, 9)];
        charge(&mut tasks, Some(0), 0, 5);
        charge(&mut tasks, None, 0, 5);
        charge(&mut tasks, Some(2), 0, 5);
        assert_eq!(account_of(tasks[0]), (7, 9));
        assert_eq!(account_of(tasks[1]), (7, 9));
    }

    // TESTS: REQ-BUD-002
    #[test]
    fn a_task_is_overdrawn_when_it_has_a_budget_and_nothing_left() {
        let tasks = [
            task(Some(BUDGET), 0, 100),
            task(Some(BUDGET), 1, 100),
            task(None, 0, 0),
        ];
        assert!(overdrawn(&tasks, 0));
        assert!(!overdrawn(&tasks, 1));
        assert!(!overdrawn(&tasks, 2));
        assert!(!overdrawn(&tasks, 3));
    }

    // TESTS: REQ-BUD-003
    #[test]
    fn the_limit_is_the_end_of_the_budget_or_of_the_period() {
        let tasks = [
            task(Some(BUDGET), 12, 100),
            task(None, 12, 100),
            task(Some(BUDGET), 0, 100),
        ];
        // What is left ends first.
        assert_eq!(expiry(&tasks, 0, 50), Some(62));
        // The period ends first.
        assert_eq!(expiry(&tasks, 0, 95), Some(100));
        // The period is over: a new one, with the whole budget.
        assert_eq!(expiry(&tasks, 0, 100), Some(130));
        assert_eq!(expiry(&tasks, 0, u64::MAX - 3), Some(u64::MAX));
        // Nothing left: at once.
        assert_eq!(expiry(&tasks, 2, 50), Some(50));
        // No budget, or no such task: no limit.
        assert_eq!(expiry(&tasks, 1, 50), None);
        assert_eq!(expiry(&tasks, 3, 50), None);
    }
}
