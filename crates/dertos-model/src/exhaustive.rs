//! Comparison of the core with the model by enumeration.
//!
//! Every table of up to [`MAX_TASKS`] tasks, with every combination of a few
//! representative priorities and states, is put through every function with
//! every representative event and time. No memory allocation and no
//! randomness, so the same check runs on the development machine and on
//! every target, and visits the same cases everywhere.

use dertos_core::kernel::{self, Event};
use dertos_core::task::{Task, TaskState};

use crate::{IDLE, agree_on_restored, agree_on_stored, compare, same_event, syscall};

/// The largest table that is enumerated.
pub const MAX_TASKS: usize = 3;

/// Representative values: the extremes and something in between.
const PRIORITIES: [u8; 3] = [0, 1, u8::MAX];
const TIMES: [u64; 3] = [0, 5, u64::MAX];
const TIDS: [usize; 5] = [0, 1, 2, MAX_TASKS, usize::MAX];
const NUMBERS: [u32; 3] = [0, 1, u32::MAX];

/// The states a task can be given: runnable, faulted, or sleeping until
/// each of [`TIMES`].
const STATES: usize = 2 + TIMES.len();

/// The number of different tasks that are enumerated.
const VARIANTS: usize = PRIORITIES.len() * STATES;

/// The task with the given number below [`VARIANTS`].
fn task(variant: usize) -> Task {
    let priority = PRIORITIES[variant % PRIORITIES.len()];
    let state = match variant / PRIORITIES.len() {
        0 => TaskState::Runnable,
        1 => TaskState::Faulted,
        sleeping => TaskState::Sleeping(TIMES[(sleeping - 2) % TIMES.len()]),
    };
    Task { priority, state }
}

/// Calls `visit` with every event that is enumerated, as a function that
/// produces it. Stops at the first error.
fn for_each_event(
    mut visit: impl FnMut(&dyn Fn() -> Event) -> Result<(), &'static str>,
) -> Result<(), &'static str> {
    visit(&|| Event::Timer)?;
    for tid in TIDS {
        visit(&|| Event::Fault { tid })?;
        for wake_at in TIMES {
            visit(&|| Event::Sleep { tid, wake_at })?;
        }
    }
    Ok(())
}

/// Compares the core with the model on every enumerated case.
///
/// Returns the number of cases, or the name of the first function whose
/// result differs from the model's.
pub fn check() -> Result<u32, &'static str> {
    let mut cases = 0u32;

    for tid in TIDS {
        for number in NUMBERS {
            for argument in TIMES {
                let decoded = kernel::syscall(tid, number, argument);
                if !same_event(&decoded, &syscall(tid, number, argument)) {
                    return Err("syscall");
                }
                cases += 1;
            }
        }
    }

    // What is kept of a state between two entries: every state, and every
    // content that the byte for its kind can have.
    for variant in 0..VARIANTS {
        if !agree_on_stored(task(variant).state) {
            return Err("store");
        }
        cases += 1;
    }
    for kind in 0..=u8::MAX {
        for time in TIMES {
            if !agree_on_restored(kind, time) {
                return Err("restore");
            }
            cases += 1;
        }
    }

    for len in 0..=MAX_TASKS {
        // Each table of this length is a number with one digit per task.
        for table in 0..VARIANTS.pow(len as u32) {
            let mut tasks = [IDLE; MAX_TASKS];
            let mut digits = table;
            for slot in &mut tasks[..len] {
                *slot = task(digits % VARIANTS);
                digits /= VARIANTS;
            }
            for now in TIMES {
                for_each_event(|event| {
                    cases += 1;
                    compare(&tasks[..len], event, now)
                })?;
            }
        }
    }
    Ok(cases)
}

#[cfg(test)]
mod tests {
    use super::*;

    // TESTS: REQ-KRN-002
    // TESTS: REQ-KRN-003
    // TESTS: REQ-SYS-001
    #[test]
    fn core_agrees_with_model_on_every_enumerated_case() {
        assert_eq!(check(), Ok(CASES));
    }

    /// What `check` returns, worked out by hand: 45 system calls, 15 states
    /// and 256 times 3 contents of what is kept of one, and for each of
    /// 1 + 15 + 225 + 3375 tables, 3 times and 21 events. The `selftest`
    /// scenario prints the same number on every target.
    const CASES: u32 = 45 + 15 + 256 * 3 + 3616 * 3 * 21;

    #[test]
    fn every_kind_of_task_is_enumerated() {
        let runnable = (0..VARIANTS).filter(|&v| matches!(task(v).state, TaskState::Runnable));
        let faulted = (0..VARIANTS).filter(|&v| matches!(task(v).state, TaskState::Faulted));
        let sleeping = (0..VARIANTS).filter(|&v| matches!(task(v).state, TaskState::Sleeping(_)));
        assert_eq!(runnable.count(), PRIORITIES.len());
        assert_eq!(faulted.count(), PRIORITIES.len());
        assert_eq!(sleeping.count(), PRIORITIES.len() * TIMES.len());
    }
}
