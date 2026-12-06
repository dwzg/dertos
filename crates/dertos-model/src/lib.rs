//! An independent reference model of the DeRTOS kernel core.
//!
//! The core (`dertos-core`) is proven against its specification in Lean, but
//! the proof is about a translation of the code, and what runs is the output
//! of a compiler. This crate states the same behaviour a second time, in a
//! different style (iterators instead of indexed loops), and checks the
//! compiled core against it:
//!
//! - with Kani, for every table of up to [`exhaustive::MAX_TASKS`] tasks and
//!   every value (`cargo xtask kani`);
//! - by enumeration over a small domain, which also runs on every target
//!   (`exhaustive::check` and `config::check`, used by the `selftest`
//!   scenario);
//! - with random tables and event sequences (the tests of this crate).
//!
//! It guards the tools, not the design: the proofs remain the evidence that
//! the core is correct.

#![no_std]
#![forbid(unsafe_code)]
#![allow(
    clippy::arithmetic_side_effects,
    reason = "The model is test code. Overflow checks are on, so an overflow in it fails the check that uses it"
)]

pub mod config;
pub mod exhaustive;

use dertos_core::kernel::{self, Decision, Event, SYS_SLEEP_UNTIL};
use dertos_core::task::{self, Stored, Task, TaskState};
use dertos_core::{sched, timer};

/// The time at which `task` wants to be woken, if it sleeps.
fn wake_time(task: &Task) -> Option<u64> {
    match task.state {
        TaskState::Sleeping(wake_at) => Some(wake_at),
        _ => None,
    }
}

/// The runnable task with the most urgent priority; among equals, the first.
pub fn pick_next(tasks: &[Task]) -> Option<usize> {
    tasks
        .iter()
        .enumerate()
        .filter(|(_, task)| matches!(task.state, TaskState::Runnable))
        .min_by_key(|(tid, task)| (task.priority, *tid))
        .map(|(tid, _)| tid)
}

/// The earliest time at which a sleeping task wants to be woken.
pub fn next_deadline(tasks: &[Task]) -> Option<u64> {
    tasks.iter().filter_map(wake_time).min()
}

/// Makes every task runnable whose wake-up time has come.
pub fn wake_expired(tasks: &mut [Task], now: u64) {
    for task in tasks {
        if wake_time(task).is_some_and(|wake_at| wake_at <= now) {
            task.state = TaskState::Runnable;
        }
    }
}

/// What system call `number` with `argument` means when task `tid` makes it.
pub fn syscall(tid: usize, number: u32, argument: u64) -> Event {
    match number {
        SYS_SLEEP_UNTIL => Event::Sleep {
            tid,
            wake_at: argument,
        },
        _ => Event::Fault { tid },
    }
}

/// One kernel entry: applies `event`, wakes the tasks that are due at `now`,
/// and decides what runs and when to wake up next.
pub fn step(tasks: &mut [Task], event: Event, now: u64) -> Decision {
    let change = match event {
        Event::Sleep { tid, wake_at } => Some((tid, TaskState::Sleeping(wake_at))),
        Event::Fault { tid } => Some((tid, TaskState::Faulted)),
        Event::Timer => None,
    };
    // Only a runnable task can cause an event; any other is ignored.
    if let Some((tid, state)) = change
        && let Some(task) = tasks.get_mut(tid)
        && matches!(task.state, TaskState::Runnable)
    {
        task.state = state;
    }
    wake_expired(tasks, now);
    Decision {
        run: pick_next(tasks),
        wake_at: next_deadline(tasks),
    }
}

/// Whether a kernel entry at time `last` can have left this state: `current`
/// is the task that the scheduler selects, and no task sleeps until a time
/// before `last`.
pub fn consistent(tasks: &[Task], current: Option<usize>, last: u64) -> bool {
    let settled = |wake_at| wake_at >= last;
    current == pick_next(tasks) && tasks.iter().filter_map(wake_time).all(settled)
}

/// The two numbers as which the kernel keeps a state between two entries.
pub fn stored(state: TaskState) -> (u8, u64) {
    match state {
        TaskState::Runnable => (0x0F, 0),
        TaskState::Sleeping(wake_at) => (0x33, wake_at),
        TaskState::Faulted => (0x55, 0),
    }
}

/// Whether the core keeps `state` as the model says, and gets it back.
pub fn agree_on_stored(state: TaskState) -> bool {
    let kept = task::store(state);
    let same = |restored: TaskState| stored(restored) == stored(state);
    (kept.kind, kept.time) == stored(state) && task::restore(kept).is_some_and(same)
}

/// Whether the core takes these two numbers for a state exactly if they are
/// what some state is kept as.
pub fn agree_on_restored(kind: u8, time: u64) -> bool {
    match task::restore(Stored { kind, time }) {
        Some(state) => stored(state) == (kind, time),
        None => ![0x0F, 0x33, 0x55].contains(&kind) || (kind != 0x33 && time != 0),
    }
}

/// Whether two task tables are equal. (The core's types do not implement
/// comparison: nothing in the kernel needs it.)
pub fn same_tasks(left: &[Task], right: &[Task]) -> bool {
    left.len() == right.len() && left.iter().zip(right).all(|(l, r)| same_task(l, r))
}

fn same_task(left: &Task, right: &Task) -> bool {
    let same_state = match (left.state, right.state) {
        (TaskState::Runnable, TaskState::Runnable) | (TaskState::Faulted, TaskState::Faulted) => {
            true
        }
        (TaskState::Sleeping(l), TaskState::Sleeping(r)) => l == r,
        _ => false,
    };
    left.priority == right.priority && same_state
}

/// Whether two events are equal.
pub fn same_event(left: &Event, right: &Event) -> bool {
    match (left, right) {
        (
            Event::Sleep {
                tid: l,
                wake_at: lw,
            },
            Event::Sleep {
                tid: r,
                wake_at: rw,
            },
        ) => l == r && lw == rw,
        (Event::Fault { tid: l }, Event::Fault { tid: r }) => l == r,
        (Event::Timer, Event::Timer) => true,
        _ => false,
    }
}

/// Runs the core and the model on the same input and names the first
/// function whose results differ.
///
/// `event` is called twice, because the core's events cannot be copied.
pub fn compare(tasks: &[Task], event: impl Fn() -> Event, now: u64) -> Result<(), &'static str> {
    if !agree_on_pick_next(tasks) {
        return Err("pick_next");
    }
    if !agree_on_next_deadline(tasks) {
        return Err("next_deadline");
    }
    if !agree_on_wake_expired(tasks, now) {
        return Err("wake_expired");
    }
    if !agree_on_step(tasks, event, now) {
        return Err("step");
    }
    if !agree_on_consistent(tasks, now) {
        return Err("consistent");
    }
    Ok(())
}

fn agree_on_pick_next(tasks: &[Task]) -> bool {
    sched::pick_next(tasks) == pick_next(tasks)
}

fn agree_on_next_deadline(tasks: &[Task]) -> bool {
    timer::next_deadline(tasks) == next_deadline(tasks)
}

fn agree_on_wake_expired(tasks: &[Task], now: u64) -> bool {
    on_two_copies(tasks, |core_tasks, model_tasks| {
        timer::wake_expired(core_tasks, now);
        wake_expired(model_tasks, now);
        true
    })
}

fn agree_on_step(tasks: &[Task], event: impl Fn() -> Event, now: u64) -> bool {
    on_two_copies(tasks, |core_tasks, model_tasks| {
        let decided = kernel::step(core_tasks, event(), now);
        let expected = step(model_tasks, event(), now);
        // The core must also accept the state that it has just left.
        decided.run == expected.run
            && decided.wake_at == expected.wake_at
            && kernel::consistent(core_tasks, decided.run, now)
    })
}

/// For every task that could be the one that runs, and for none.
fn agree_on_consistent(tasks: &[Task], last: u64) -> bool {
    let agree =
        |current| kernel::consistent(tasks, current, last) == consistent(tasks, current, last);
    agree(None) && (0..=tasks.len()).all(|tid| agree(Some(tid)))
}

/// Gives `run` two copies of `tasks`, one for the core and one for the
/// model. Returns whether `run` was satisfied and left the copies equal.
/// Tables longer than [`exhaustive::MAX_TASKS`] cannot be compared.
fn on_two_copies(tasks: &[Task], run: impl FnOnce(&mut [Task], &mut [Task]) -> bool) -> bool {
    let mut copies = [[IDLE; exhaustive::MAX_TASKS]; 2];
    let [core_tasks, model_tasks] = &mut copies;
    let (Some(core_tasks), Some(model_tasks)) = (
        core_tasks.get_mut(..tasks.len()),
        model_tasks.get_mut(..tasks.len()),
    ) else {
        return false;
    };
    core_tasks.copy_from_slice(tasks);
    model_tasks.copy_from_slice(tasks);
    run(core_tasks, model_tasks) && same_tasks(core_tasks, model_tasks)
}

const IDLE: Task = Task {
    priority: 0,
    state: TaskState::Faulted,
};

/// Model-checked comparison (run with `cargo kani`): for every table of up
/// to [`exhaustive::MAX_TASKS`] tasks and every value, the core and the model
/// agree.
///
/// Each harness goes through the table lengths one by one. A length chosen
/// by the model checker would make every copy of a table a copy of unknown
/// size, which costs the solver minutes instead of seconds.
#[cfg(kani)]
mod proofs {
    use super::*;

    fn any_table() -> [Task; exhaustive::MAX_TASKS] {
        core::array::from_fn(|_| {
            let state = match kani::any::<u8>() {
                0 => TaskState::Runnable,
                1 => TaskState::Faulted,
                _ => TaskState::Sleeping(kani::any()),
            };
            Task {
                priority: kani::any(),
                state,
            }
        })
    }

    // MODEL-CHECKS: REQ-SCHED-001
    // MODEL-CHECKS: REQ-SCHED-002
    #[kani::proof]
    #[kani::unwind(5)]
    fn pick_next_agrees_with_model() {
        let table = any_table();
        for len in 0..=table.len() {
            assert!(agree_on_pick_next(&table[..len]));
        }
    }

    // MODEL-CHECKS: REQ-TIME-001
    #[kani::proof]
    #[kani::unwind(5)]
    fn next_deadline_agrees_with_model() {
        let table = any_table();
        for len in 0..=table.len() {
            assert!(agree_on_next_deadline(&table[..len]));
        }
    }

    // MODEL-CHECKS: REQ-TIME-002
    #[kani::proof]
    #[kani::unwind(5)]
    fn wake_expired_agrees_with_model() {
        let (table, now) = (any_table(), kani::any());
        for len in 0..=table.len() {
            assert!(agree_on_wake_expired(&table[..len], now));
        }
    }

    // MODEL-CHECKS: REQ-KRN-002
    // MODEL-CHECKS: REQ-FLT-001
    #[kani::proof]
    #[kani::unwind(5)]
    fn step_agrees_with_model() {
        let (table, now) = (any_table(), kani::any());
        let (kind, tid, wake_at): (u8, usize, u64) = kani::any();
        let event = || match kind {
            0 => Event::Timer,
            1 => Event::Fault { tid },
            _ => Event::Sleep { tid, wake_at },
        };
        for len in 0..=table.len() {
            assert!(agree_on_step(&table[..len], event, now));
        }
    }

    // MODEL-CHECKS: REQ-KRN-003
    #[kani::proof]
    #[kani::unwind(5)]
    fn consistent_agrees_with_model() {
        let (table, current, last) = (any_table(), kani::any(), kani::any());
        for len in 0..=table.len() {
            let tasks = &table[..len];
            assert!(kernel::consistent(tasks, current, last) == consistent(tasks, current, last));
        }
    }

    // MODEL-CHECKS: REQ-KRN-003
    #[kani::proof]
    fn a_state_is_kept_as_the_model_says_and_nothing_else_is_taken_for_one() {
        let state = match kani::any::<u8>() {
            0 => TaskState::Runnable,
            1 => TaskState::Faulted,
            _ => TaskState::Sleeping(kani::any()),
        };
        assert!(agree_on_stored(state));
        assert!(agree_on_restored(kani::any(), kani::any()));
    }

    // MODEL-CHECKS: REQ-SYS-001
    #[kani::proof]
    fn syscall_agrees_with_model() {
        let (tid, number, argument) = kani::any();
        let decoded = kernel::syscall(tid, number, argument);
        assert!(same_event(&decoded, &syscall(tid, number, argument)));
    }
}
