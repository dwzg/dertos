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

use dertos_core::config::Channel;
use dertos_core::kernel::{
    self, Decision, Event, SYS_RECEIVE, SYS_REPLY, SYS_SEND, SYS_SLEEP_UNTIL,
};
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

/// What system call `number` means when task `tid` makes it and names the
/// task `partner` and the time `time`.
pub fn syscall(tid: usize, number: u32, partner: usize, time: u64) -> Event {
    match number {
        SYS_SLEEP_UNTIL => Event::Sleep { tid, wake_at: time },
        SYS_SEND => Event::Send { tid, to: partner },
        SYS_RECEIVE => Event::Receive { tid },
        SYS_REPLY => Event::Reply { tid, to: partner },
        _ => Event::Fault { tid },
    }
}

/// The task that `task` waits for: the one it has sent a message to, until
/// that one has answered.
fn partner(task: &Task) -> Option<usize> {
    match task.state {
        TaskState::Sending(to) | TaskState::Awaiting(to) => Some(to),
        _ => None,
    }
}

/// Whether there is a channel from task `from` to task `to`.
fn permitted(channels: &[Channel], from: usize, to: usize) -> bool {
    channels
        .iter()
        .any(|channel| (channel.from, channel.to) == (from, to))
}

/// Whether every task that waits for a task has a channel to it.
pub fn waits_permitted(tasks: &[Task], channels: &[Channel]) -> bool {
    let has_channel = |(tid, task)| partner(task).is_none_or(|to| permitted(channels, tid, to));
    tasks.iter().enumerate().all(has_channel)
}

/// The task that an event comes from, unless it comes from the timer.
fn source(event: &Event) -> Option<usize> {
    match *event {
        Event::Timer => None,
        Event::Sleep { tid, .. }
        | Event::Send { tid, .. }
        | Event::Receive { tid }
        | Event::Reply { tid, .. }
        | Event::Fault { tid } => Some(tid),
    }
}

/// Gives task `tid` another state.
fn set(tasks: &mut [Task], tid: usize, state: TaskState) {
    if let Some(task) = tasks.get_mut(tid) {
        task.state = state;
    }
}

/// Stops task `tid`: it has faulted, and whoever waited for it continues.
fn stop(tasks: &mut [Task], tid: usize) {
    for (index, task) in tasks.iter_mut().enumerate() {
        if index == tid {
            task.state = TaskState::Faulted;
        } else if partner(task) == Some(tid) {
            task.state = TaskState::Runnable;
        }
    }
}

/// What `event` does to the tasks, given that the task `tid` that it comes
/// from is runnable. Returns the message that is handed over: from the
/// first task to the second.
fn apply(
    tasks: &mut [Task],
    channels: &[Channel],
    tid: usize,
    event: Event,
) -> Option<(usize, usize)> {
    let state = |tasks: &[Task], tid: usize| tasks.get(tid).map(|task| task.state);
    match event {
        Event::Timer => None,
        Event::Sleep { wake_at, .. } => {
            set(tasks, tid, TaskState::Sleeping(wake_at));
            None
        }
        Event::Fault { .. } => {
            stop(tasks, tid);
            None
        }
        Event::Send { to, .. } => {
            let receiver = state(tasks, to).filter(|_| permitted(channels, tid, to));
            match receiver {
                // A task that waits for a message gets it at once.
                Some(TaskState::Receiving) => {
                    set(tasks, to, TaskState::Runnable);
                    set(tasks, tid, TaskState::Awaiting(to));
                    Some((tid, to))
                }
                // A message to a task that has faulted fails at once.
                Some(TaskState::Faulted) => None,
                Some(_) => {
                    set(tasks, tid, TaskState::Sending(to));
                    None
                }
                None => {
                    stop(tasks, tid);
                    None
                }
            }
        }
        Event::Receive { .. } => {
            let sender = tasks
                .iter()
                .enumerate()
                .filter(|(_, task)| matches!(task.state, TaskState::Sending(to) if to == tid))
                .min_by_key(|(from, task)| (task.priority, *from))
                .map(|(from, _)| from);
            match sender {
                Some(from) => {
                    set(tasks, from, TaskState::Awaiting(tid));
                    Some((from, tid))
                }
                None => {
                    set(tasks, tid, TaskState::Receiving);
                    None
                }
            }
        }
        Event::Reply { to, .. } => {
            if matches!(state(tasks, to), Some(TaskState::Awaiting(of)) if of == tid) {
                set(tasks, to, TaskState::Runnable);
                Some((tid, to))
            } else {
                stop(tasks, tid);
                None
            }
        }
    }
}

/// One kernel entry: applies `event`, wakes the tasks that are due at `now`,
/// and decides what runs, when to wake up next, and which message is handed
/// over.
pub fn step(tasks: &mut [Task], channels: &[Channel], event: Event, now: u64) -> Decision {
    // Only a runnable task can cause an event; any other is ignored.
    let runs = |tid: usize| {
        tasks
            .get(tid)
            .is_some_and(|task| matches!(task.state, TaskState::Runnable))
    };
    let deliver = match source(&event) {
        Some(tid) if runs(tid) => apply(tasks, channels, tid, event),
        _ => None,
    };
    wake_expired(tasks, now);
    Decision {
        run: pick_next(tasks),
        wake_at: next_deadline(tasks),
        deliver,
    }
}

/// Whether a kernel entry at time `last` can have left this state: `current`
/// is the task that the scheduler selects, no task sleeps until a time
/// before `last`, and every task that waits for a task has a channel to it.
pub fn consistent(tasks: &[Task], channels: &[Channel], current: Option<usize>, last: u64) -> bool {
    let settled = |wake_at| wake_at >= last;
    current == pick_next(tasks)
        && tasks.iter().filter_map(wake_time).all(settled)
        && waits_permitted(tasks, channels)
}

/// The three numbers as which the kernel keeps a state between two entries.
pub fn stored(state: TaskState) -> (u8, u64, usize) {
    match state {
        TaskState::Runnable => (0x0F, 0, 0),
        TaskState::Sleeping(wake_at) => (0x33, wake_at, 0),
        TaskState::Faulted => (0x55, 0, 0),
        TaskState::Receiving => (0x3C, 0, 0),
        TaskState::Sending(to) => (0x5A, 0, to),
        TaskState::Awaiting(to) => (0x66, 0, to),
    }
}

/// Whether the core keeps `state` as the model says, and gets it back.
pub fn agree_on_stored(state: TaskState) -> bool {
    let kept = task::store(state);
    let same = |restored: TaskState| stored(restored) == stored(state);
    (kept.kind, kept.time, kept.partner) == stored(state) && task::restore(kept).is_some_and(same)
}

/// Whether the core takes these three numbers for a state exactly if they
/// are what some state is kept as.
pub fn agree_on_restored(kind: u8, time: u64, partner: usize) -> bool {
    let kept = Stored {
        kind,
        time,
        partner,
    };
    match task::restore(kept) {
        Some(state) => stored(state) == (kind, time, partner),
        None => match kind {
            0x33 => partner != 0,
            0x5A | 0x66 => time != 0,
            0x0F | 0x55 | 0x3C => time != 0 || partner != 0,
            _ => true,
        },
    }
}

/// Whether two task tables are equal. (The core's types do not implement
/// comparison: nothing in the kernel needs it.)
pub fn same_tasks(left: &[Task], right: &[Task]) -> bool {
    left.len() == right.len() && left.iter().zip(right).all(|(l, r)| same_task(l, r))
}

fn same_task(left: &Task, right: &Task) -> bool {
    left.priority == right.priority && stored(left.state) == stored(right.state)
}

/// Whether two events are equal.
pub fn same_event(left: &Event, right: &Event) -> bool {
    // The kind of event, and the task and the time that it names.
    let parts = |event: &Event| match *event {
        Event::Timer => (0, 0, 0),
        Event::Sleep { wake_at, .. } => (1, 0, wake_at),
        Event::Send { to, .. } => (2, to, 0),
        Event::Receive { .. } => (3, 0, 0),
        Event::Reply { to, .. } => (4, to, 0),
        Event::Fault { .. } => (5, 0, 0),
    };
    source(left) == source(right) && parts(left) == parts(right)
}

/// Runs the core and the model on the same input and names the first
/// function whose results differ.
///
/// `event` is called twice, because the core's events cannot be copied.
pub fn compare(
    tasks: &[Task],
    channels: &[Channel],
    event: impl Fn() -> Event,
    now: u64,
) -> Result<(), &'static str> {
    if !agree_on_pick_next(tasks) {
        return Err("pick_next");
    }
    if !agree_on_next_deadline(tasks) {
        return Err("next_deadline");
    }
    if !agree_on_wake_expired(tasks, now) {
        return Err("wake_expired");
    }
    if !agree_on_step(tasks, channels, event, now) {
        return Err("step");
    }
    if !agree_on_consistent(tasks, channels, now) {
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

fn agree_on_step(
    tasks: &[Task],
    channels: &[Channel],
    event: impl Fn() -> Event,
    now: u64,
) -> bool {
    on_two_copies(tasks, |core_tasks, model_tasks| {
        let decided = kernel::step(core_tasks, channels, event(), now);
        let expected = step(model_tasks, channels, event(), now);
        // The core must also accept the state that it has just left, if it
        // started from one in which nobody waited without a channel.
        let left_consistent = kernel::consistent(core_tasks, channels, decided.run, now);
        decided.run == expected.run
            && decided.wake_at == expected.wake_at
            && decided.deliver == expected.deliver
            && (left_consistent || !waits_permitted(tasks, channels))
    })
}

/// For every task that could be the one that runs, and for none.
fn agree_on_consistent(tasks: &[Task], channels: &[Channel], last: u64) -> bool {
    let agree = |current| {
        kernel::consistent(tasks, channels, current, last)
            == consistent(tasks, channels, current, last)
    };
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

    fn any_state() -> TaskState {
        match kani::any::<u8>() {
            0 => TaskState::Runnable,
            1 => TaskState::Faulted,
            2 => TaskState::Receiving,
            3 => TaskState::Sending(kani::any()),
            4 => TaskState::Awaiting(kani::any()),
            _ => TaskState::Sleeping(kani::any()),
        }
    }

    fn any_table() -> [Task; exhaustive::MAX_TASKS] {
        core::array::from_fn(|_| Task {
            priority: kani::any(),
            state: any_state(),
        })
    }

    /// Up to two channels between any tasks.
    fn any_channels() -> ([Channel; 2], usize) {
        let channels = core::array::from_fn(|_| Channel {
            from: kani::any(),
            to: kani::any(),
        });
        (channels, kani::any_where(|count| *count <= 2))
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
    // MODEL-CHECKS: REQ-IPC-001
    // MODEL-CHECKS: REQ-IPC-002
    // MODEL-CHECKS: REQ-IPC-003
    #[kani::proof]
    #[kani::unwind(5)]
    fn step_agrees_with_model() {
        let (table, now) = (any_table(), kani::any());
        let (channels, count) = any_channels();
        let (kind, tid, to, wake_at): (u8, usize, usize, u64) = kani::any();
        let event = || match kind {
            0 => Event::Timer,
            1 => Event::Fault { tid },
            2 => Event::Send { tid, to },
            3 => Event::Receive { tid },
            4 => Event::Reply { tid, to },
            _ => Event::Sleep { tid, wake_at },
        };
        for len in 0..=table.len() {
            assert!(agree_on_step(&table[..len], &channels[..count], event, now));
        }
    }

    // MODEL-CHECKS: REQ-KRN-003
    #[kani::proof]
    #[kani::unwind(5)]
    fn consistent_agrees_with_model() {
        let (table, current, last) = (any_table(), kani::any(), kani::any());
        let (channels, count) = any_channels();
        let channels = &channels[..count];
        for len in 0..=table.len() {
            let tasks = &table[..len];
            assert!(
                kernel::consistent(tasks, channels, current, last)
                    == consistent(tasks, channels, current, last)
            );
        }
    }

    // MODEL-CHECKS: REQ-KRN-003
    #[kani::proof]
    fn a_state_is_kept_as_the_model_says_and_nothing_else_is_taken_for_one() {
        assert!(agree_on_stored(any_state()));
        assert!(agree_on_restored(kani::any(), kani::any(), kani::any()));
    }

    // MODEL-CHECKS: REQ-SYS-001
    #[kani::proof]
    fn syscall_agrees_with_model() {
        let (tid, number, partner, time) = kani::any();
        let decoded = kernel::syscall(tid, number, partner, time);
        assert!(same_event(&decoded, &syscall(tid, number, partner, time)));
    }
}
