//! Comparison of the core with the model by enumeration.
//!
//! Tables of up to [`MAX_TASKS`] tasks, with combinations of a few
//! representative priorities, states and notifications, and with two ways
//! in which their faults are dealt with and in which they let the machine
//! sleep, are put through every function
//! with every representative event and time: every table of up to two
//! tasks, and every fifty-third of those of three. No memory
//! allocation and no randomness, so the same check runs on the development
//! machine and on every target, and visits the same cases everywhere.

use dertos_core::config::{Budget, Channel, Interrupt, OnFault, Signal, SleepState};
use dertos_core::kernel::{self, Event};
use dertos_core::task::{Task, TaskState};

use crate::{IDLE, Tables, agree_on_restored, agree_on_stored, compare, same_event, syscall};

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
const NUMBERS: [u32; 10] = [0, 1, 2, 3, 4, 5, 6, 7, 8, u32::MAX];

/// The tasks that a task is made to wait for, and that a message or an
/// answer is addressed to: two that can exist, and one that cannot.
const PARTNERS: [usize; 3] = [0, 1, MAX_TASKS];

/// Who may send to whom: the second task and the third to the first.
const CHANNELS: [Channel; 2] = [Channel { from: 1, to: 0 }, Channel { from: 2, to: 0 }];

/// Who may notify whom: the first task the second with one notification,
/// and the second the first with two.
const SIGNALS: [Signal; 2] = [
    Signal {
        from: 0,
        to: 1,
        bits: 0b01,
    },
    Signal {
        from: 1,
        to: 0,
        bits: 0b11,
    },
];

/// The notifications that a task sets for another: none, one that both
/// signals include, and one that only the second does.
const BITS: [u32; 3] = [0, 0b01, 0b10];

/// The notifications that a task has not taken: none, or one.
const PENDING: [u32; 2] = [0, 0b10];

/// Which interrupt belongs to whom: one to each of the first two tasks,
/// with a notification that no signal includes. The second entry for the
/// first line counts for nothing.
const INTERRUPTS: [Interrupt; 3] = [
    Interrupt {
        line: 0,
        owner: 0,
        bits: 0b100,
    },
    Interrupt {
        line: 0,
        owner: 1,
        bits: 0b100,
    },
    Interrupt {
        line: 1,
        owner: 1,
        bits: 0b100,
    },
];

/// What the faults of the tasks of a table mean, in two ways. The safe
/// state for the first task, which is the supervisor of the second, which
/// is that of the third but gets no notification. And a supervisor that
/// comes later in the table, one that cannot exist, and none.
const POLICIES: [[OnFault; MAX_TASKS]; 2] = [
    [OnFault::Halt, report(0, 0b1000), report(1, 0)],
    [report(1, 0b1000), report(MAX_TASKS, 0b1000), OnFault::Stop],
];

/// The sleep states of the machine: waking from the first takes less than
/// the longest time that there can be left, and waking from the second
/// does not.
const SLEEPS: [SleepState; 2] = [SleepState { wake: 1 }, SleepState { wake: u64::MAX }];

/// How deep each task of a table lets the machine sleep while it waits for
/// a message, in two ways: not at all, into the first state and into the
/// second; and deeper than there is, into the second and into the first.
const DEPTHS: [[usize; MAX_TASKS]; 2] = [[0, 1, 2], [usize::MAX, 2, 1]];

/// The budget of each task of a table, with what it has left and until
/// when, in two ways. None, the least in the longest period with nothing
/// left, and the most in the shortest with something left. And the least
/// with a period that is over, none although an account is kept, and a
/// budget of nothing, which the validator refuses.
const BUDGETS: [[(Option<Budget>, u64, u64); MAX_TASKS]; 2] = [
    [
        (None, 0, 0),
        (budget(1, u64::MAX), 0, u64::MAX),
        (budget(u64::MAX, 1), 1, u64::MAX),
    ],
    [
        (budget(1, 1), 1, 0),
        (None, u64::MAX, u64::MAX),
        (budget(0, 0), 0, u64::MAX),
    ],
];

/// The times of two entries, one after the other: no time between them,
/// and all the time there is. The check also runs on every target, where
/// a third pair would make it half as long again; Kani covers every pair.
const ENTRIES: [(u64, u64); 2] = [(0, 0), (0, u64::MAX)];

const fn budget(ticks: u64, period: u64) -> Option<Budget> {
    Some(Budget { ticks, period })
}

const fn report(to: usize, bits: u32) -> OnFault {
    OnFault::Report { to, bits }
}

/// The interrupt lines: those of the table, and one that it does not have.
const LINES: [u32; 3] = [0, 1, 2];

/// The tables.
const TABLES: Tables = Tables {
    channels: &CHANNELS,
    signals: &SIGNALS,
    interrupts: &INTERRUPTS,
    sleeps: &SLEEPS,
};

/// The states a task can be given: runnable, faulted, waiting for a
/// message, sleeping until each of [`TIMES`], waiting for a message until
/// each of them, and waiting for each of [`PARTNERS`] to take its message
/// or to answer it.
const STATES: usize = 3 + 2 * TIMES.len() + 2 * PARTNERS.len();

/// The number of different tasks that are enumerated.
const VARIANTS: usize = PRIORITIES.len() * PENDING.len() * STATES;

/// Of the tables of each length, every how manyeth is visited. The step for
/// the longest has no divisor in common with [`VARIANTS`], so every kind of
/// task is still met at every place in the table.
const EVERY: [usize; MAX_TASKS + 1] = [1, 1, 1, 53];

/// The task with the given number below [`VARIANTS`].
fn task(variant: usize) -> Task {
    let priority = PRIORITIES[variant % PRIORITIES.len()];
    let rest = variant / PRIORITIES.len();
    let pending = PENDING[rest % PENDING.len()];
    let state = match rest / PENDING.len() {
        0 => TaskState::Runnable,
        1 => TaskState::Faulted,
        2 => TaskState::Receiving(None),
        sleeping @ 3..=4 => TaskState::Sleeping(TIMES[sleeping - 3]),
        receiving @ 5..=6 => TaskState::Receiving(Some(TIMES[receiving - 5])),
        sending @ 7..=9 => TaskState::Sending(PARTNERS[sending - 7]),
        waiting => TaskState::Awaiting(PARTNERS[(waiting - 10) % PARTNERS.len()]),
    };
    Task {
        priority,
        state,
        pending,
        ..IDLE
    }
}

/// Calls `visit` with every event that is enumerated, as a function that
/// produces it. Stops at the first error.
fn for_each_event(
    mut visit: impl FnMut(&dyn Fn() -> Event) -> Result<(), &'static str>,
) -> Result<(), &'static str> {
    visit(&|| Event::Timer)?;
    for line in LINES {
        visit(&|| Event::Interrupt { line })?;
    }
    for tid in TIDS {
        for line in LINES {
            visit(&|| Event::Enable { tid, line })?;
        }
        visit(&|| Event::Fault { tid })?;
        for task in PARTNERS {
            visit(&|| Event::Restart { tid, task })?;
        }
        visit(&|| Event::Receive { tid, until: None })?;
        for time in TIMES {
            visit(&|| Event::Sleep { tid, wake_at: time })?;
            let until = Some(time);
            visit(&|| Event::Receive { tid, until })?;
        }
        for to in PARTNERS {
            visit(&|| Event::Send { tid, to })?;
            visit(&|| Event::Reply { tid, to })?;
            for bits in BITS {
                visit(&|| Event::Notify { tid, to, bits })?;
            }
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
                for (bits, time) in BITS.into_iter().zip(TIMES.into_iter().cycle()) {
                    let decoded = kernel::syscall(tid, number, partner, bits, time);
                    if !same_event(&decoded, &syscall(tid, number, partner, bits, time)) {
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
        for table in (0..VARIANTS.pow(len as u32)).step_by(EVERY[len]) {
            for ((policies, depths), budgets) in POLICIES.into_iter().zip(DEPTHS).zip(BUDGETS) {
                let mut tasks = [IDLE; MAX_TASKS];
                let mut digits = table;
                let ways = policies.into_iter().zip(depths).zip(budgets);
                for (slot, ((on_fault, depth), (budget, left, until))) in
                    tasks[..len].iter_mut().zip(ways)
                {
                    *slot = Task {
                        on_fault,
                        depth,
                        budget,
                        left,
                        until,
                        ..task(digits % VARIANTS)
                    };
                    digits /= VARIANTS;
                }
                for (last, now) in ENTRIES {
                    for_each_event(|event| {
                        cases += 1;
                        compare(&tasks[..len], TABLES, event, last, now)
                    })?;
                }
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
    // TESTS: REQ-SLP-001
    // TESTS: REQ-SLP-002
    // TESTS: REQ-SLP-003
    // TESTS: REQ-BUD-001
    // TESTS: REQ-BUD-002
    // TESTS: REQ-BUD-003
    // TESTS: REQ-BUD-004
    // TESTS: REQ-IPC-006
    #[test]
    fn core_agrees_with_model_on_every_enumerated_case() {
        assert_eq!(check(), Ok(CASES));
    }

    /// What `check` returns, worked out by hand: 450 system calls, 52 states
    /// and 256 times 6 contents of what is kept of one, and for each of
    /// 1 + 52 + 2704 + 2653 tables, 2 ways to deal with faults, to let the
    /// machine sleep and to limit the time of the tasks, 2 pairs of times
    /// and 139 events. The `selftest` scenario prints the same number on
    /// every target.
    const CASES: u32 = 450 + 52 + 256 * 6 + 5410 * 2 * 2 * 139;

    #[test]
    fn every_kind_of_task_is_enumerated() {
        let count = |wanted: fn(TaskState) -> bool| {
            (0..VARIANTS).filter(|&v| wanted(task(v).state)).count()
        };
        let each = PRIORITIES.len() * PENDING.len();
        assert_eq!(count(|s| matches!(s, TaskState::Runnable)), each);
        assert_eq!(count(|s| matches!(s, TaskState::Faulted)), each);
        assert_eq!(count(|s| matches!(s, TaskState::Receiving(None))), each);
        let (times, partners) = (TIMES.len(), PARTNERS.len());
        assert_eq!(count(|s| matches!(s, TaskState::Sleeping(_))), each * times);
        assert_eq!(
            count(|s| matches!(s, TaskState::Receiving(Some(_)))),
            each * times
        );
        assert_eq!(
            count(|s| matches!(s, TaskState::Sending(_))),
            each * partners
        );
        assert_eq!(
            count(|s| matches!(s, TaskState::Awaiting(_))),
            each * partners
        );
        // Each partner occurs, and each state with and without a
        // notification.
        for partner in PARTNERS {
            let waits = |v| matches!(task(v).state, TaskState::Sending(p) if p == partner);
            let awaits = |v| matches!(task(v).state, TaskState::Awaiting(p) if p == partner);
            assert_eq!((0..VARIANTS).filter(|&v| waits(v)).count(), each);
            assert_eq!((0..VARIANTS).filter(|&v| awaits(v)).count(), each);
        }
        for pending in PENDING {
            let has = |v: &usize| task(*v).pending == pending;
            assert_eq!((0..VARIANTS).filter(has).count(), VARIANTS / PENDING.len());
        }
    }

    #[test]
    fn the_tables_that_are_left_out_leave_no_kind_of_task_out() {
        // In the tables of three tasks that are visited, every kind of
        // task occurs at every place.
        let step = EVERY[MAX_TASKS];
        for place in 0..MAX_TASKS as u32 {
            let mut seen = [false; VARIANTS];
            for table in (0..VARIANTS.pow(MAX_TASKS as u32)).step_by(step) {
                seen[table / VARIANTS.pow(place) % VARIANTS] = true;
            }
            assert!(seen.iter().all(|seen| *seen));
        }
    }
}
