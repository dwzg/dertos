//! Comparison of the core with the model by enumeration.
//!
//! Every table of up to [`MAX_TASKS`] tasks, with every combination of a few
//! representative priorities and states, is put through every function with
//! every representative event and time. No memory allocation and no
//! randomness, so the same check runs on the development machine and on
//! every target, and visits the same cases everywhere.

use dertos_core::config::Channel;
use dertos_core::kernel::{self, Event};
use dertos_core::task::{Task, TaskState};

use crate::{IDLE, agree_on_restored, agree_on_stored, compare, same_event, syscall};

/// The largest table that is enumerated.
pub const MAX_TASKS: usize = 3;

/// Representative values: the extremes, and for what names a task or a
/// system call also something in between. Priorities and times are only
/// ever compared, and two values give every outcome of a comparison; a
/// third would make the check, which also runs on every target, three
/// times as long. Kani covers every value.
const PRIORITIES: [u8; 2] = [0, u8::MAX];
const TIMES: [u64; 2] = [0, u64::MAX];
const TIDS: [usize; 5] = [0, 1, 2, MAX_TASKS, usize::MAX];
const NUMBERS: [u32; 6] = [0, 1, 2, 3, 4, u32::MAX];

/// The tasks that a task is made to wait for, and that a message or an
/// answer is addressed to: two that can exist, and one that cannot.
const PARTNERS: [usize; 3] = [0, 1, MAX_TASKS];

/// Who may send to whom: the second task and the third to the first.
const CHANNELS: [Channel; 2] = [Channel { from: 1, to: 0 }, Channel { from: 2, to: 0 }];

/// The states a task can be given: runnable, faulted, waiting for a
/// message, sleeping until each of [`TIMES`], and waiting for each of
/// [`PARTNERS`] to take its message or to answer it.
const STATES: usize = 3 + TIMES.len() + 2 * PARTNERS.len();

/// The number of different tasks that are enumerated.
const VARIANTS: usize = PRIORITIES.len() * STATES;

/// The task with the given number below [`VARIANTS`].
fn task(variant: usize) -> Task {
    let priority = PRIORITIES[variant % PRIORITIES.len()];
    let state = match variant / PRIORITIES.len() {
        0 => TaskState::Runnable,
        1 => TaskState::Faulted,
        2 => TaskState::Receiving,
        3..=4 => TaskState::Sleeping(TIMES[variant / PRIORITIES.len() - 3]),
        5..=7 => TaskState::Sending(PARTNERS[variant / PRIORITIES.len() - 5]),
        waiting => TaskState::Awaiting(PARTNERS[(waiting - 8) % PARTNERS.len()]),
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
        visit(&|| Event::Receive { tid })?;
        for wake_at in TIMES {
            visit(&|| Event::Sleep { tid, wake_at })?;
        }
        for to in PARTNERS {
            visit(&|| Event::Send { tid, to })?;
            visit(&|| Event::Reply { tid, to })?;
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
            for partner in PARTNERS {
                for time in TIMES {
                    let decoded = kernel::syscall(tid, number, partner, time);
                    if !same_event(&decoded, &syscall(tid, number, partner, time)) {
                        return Err("syscall");
                    }
                    cases += 1;
                }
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
            for partner in PARTNERS {
                if !agree_on_restored(kind, time, partner) {
                    return Err("restore");
                }
                cases += 1;
            }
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
                    compare(&tasks[..len], &CHANNELS, event, now)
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

    /// What `check` returns, worked out by hand: 180 system calls, 22 states
    /// and 256 times 6 contents of what is kept of one, and for each of
    /// 1 + 22 + 484 + 10648 tables, 2 times and 51 events. The `selftest`
    /// scenario prints the same number on every target.
    const CASES: u32 = 180 + 22 + 256 * 6 + 11155 * 2 * 51;

    #[test]
    fn every_kind_of_task_is_enumerated() {
        let count = |wanted: fn(TaskState) -> bool| {
            (0..VARIANTS).filter(|&v| wanted(task(v).state)).count()
        };
        assert_eq!(
            count(|s| matches!(s, TaskState::Runnable)),
            PRIORITIES.len()
        );
        assert_eq!(count(|s| matches!(s, TaskState::Faulted)), PRIORITIES.len());
        assert_eq!(
            count(|s| matches!(s, TaskState::Receiving)),
            PRIORITIES.len()
        );
        let (times, partners) = (TIMES.len(), PARTNERS.len());
        assert_eq!(
            count(|s| matches!(s, TaskState::Sleeping(_))),
            PRIORITIES.len() * times
        );
        assert_eq!(
            count(|s| matches!(s, TaskState::Sending(_))),
            PRIORITIES.len() * partners
        );
        assert_eq!(
            count(|s| matches!(s, TaskState::Awaiting(_))),
            PRIORITIES.len() * partners
        );
        // Each partner and each time occurs.
        for partner in PARTNERS {
            let waits = |v| matches!(task(v).state, TaskState::Sending(p) if p == partner);
            let awaits = |v| matches!(task(v).state, TaskState::Awaiting(p) if p == partner);
            assert_eq!(
                (0..VARIANTS).filter(|&v| waits(v)).count(),
                PRIORITIES.len()
            );
            assert_eq!(
                (0..VARIANTS).filter(|&v| awaits(v)).count(),
                PRIORITIES.len()
            );
        }
    }
}
