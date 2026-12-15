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

pub mod checksum;
pub mod config;
pub mod exhaustive;
pub mod hmac;
pub mod lms;
pub mod sha256;
pub mod update;

use dertos_core::config::{Budget, Channel, Interrupt, OnFault, Signal, SleepState};
use dertos_core::kernel::{
    self, Decision, Effect, Event, SYS_ENABLE, SYS_NOTIFY, SYS_RECEIVE, SYS_RECEIVE_UNTIL,
    SYS_REPLY, SYS_RESTART, SYS_SEND, SYS_SLEEP_UNTIL,
};
use dertos_core::task::{self, Stored, Task, TaskState};
use dertos_core::{budget, idle, sched, timer};

/// The time at which `task` runs again by itself: when it sleeps, and when
/// it waits for a message with a time limit.
fn wake_time(task: &Task) -> Option<u64> {
    match task.state {
        TaskState::Sleeping(time) | TaskState::Receiving(Some(time)) => Some(time),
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

/// What a task with the budget `budget` has left when it runs at `time`,
/// and until when: what its account says while its period lasts, and after
/// that all of it, in a period that begins at `time`.
fn account(task: &Task, budget: Budget, time: u64) -> (u64, u64) {
    if time < task.until {
        (task.left, task.until)
    } else {
        (budget.ticks, time.saturating_add(budget.period))
    }
}

/// Whether `task` has a budget and has used it up.
fn spent(task: &Task) -> bool {
    task.budget.is_some() && task.left == 0
}

/// Takes the time from `last` to `now` from the budget of the task that
/// ran in it.
fn charge(tasks: &mut [Task], last: u64, now: u64) {
    let ran = pick_next(tasks).and_then(|tid| tasks.get_mut(tid));
    if let Some(task) = ran
        && let Some(budget) = task.budget
    {
        let (had, until) = account(task, budget, last);
        task.left = had.saturating_sub(now.saturating_sub(last));
        task.until = until;
    }
}

/// The time by which the kernel must be entered again while the task `tid`
/// runs from `now` on: when its budget is used up or its period ends,
/// whichever comes first.
pub fn expiry(tasks: &[Task], tid: usize, now: u64) -> Option<u64> {
    let task = tasks.get(tid)?;
    let (left, until) = account(task, task.budget?, now);
    Some(now.saturating_add(left).min(until))
}

/// What system call `number` means when task `tid` makes it and names the
/// task `partner` and the time `time`, and gives `word` as the
/// notifications or the interrupt line that it is about.
pub fn syscall(tid: usize, number: u32, partner: usize, word: u32, time: u64) -> Event {
    let (to, task, bits, line) = (partner, partner, word, word);
    match number {
        SYS_SLEEP_UNTIL => Event::Sleep { tid, wake_at: time },
        SYS_SEND => Event::Send { tid, to },
        SYS_RECEIVE => Event::Receive { tid, until: None },
        SYS_RECEIVE_UNTIL => Event::Receive {
            tid,
            until: Some(time),
        },
        SYS_REPLY => Event::Reply { tid, to },
        SYS_NOTIFY => Event::Notify { tid, to, bits },
        SYS_ENABLE => Event::Enable { tid, line },
        SYS_RESTART => Event::Restart { tid, task },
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

/// Whether no task waits for a message although it has a notification that
/// it has not taken.
pub fn attentive(tasks: &[Task]) -> bool {
    let waits = |task: &&Task| matches!(task.state, TaskState::Receiving(_));
    tasks.iter().filter(waits).all(|task| task.pending == 0)
}

/// Whether one signal lets task `from` set every one of `bits` for task
/// `to`.
fn allowed(signals: &[Signal], from: usize, to: usize, bits: u32) -> bool {
    let lets = |signal: &Signal| (signal.from, signal.to) == (from, to) && bits & !signal.bits == 0;
    signals.iter().any(lets)
}

/// The task that an event comes from, unless it comes from the timer or
/// from a device.
fn source(event: &Event) -> Option<usize> {
    match *event {
        Event::Timer | Event::Interrupt { .. } => None,
        Event::Sleep { tid, .. }
        | Event::Send { tid, .. }
        | Event::Receive { tid, .. }
        | Event::Reply { tid, .. }
        | Event::Notify { tid, .. }
        | Event::Enable { tid, .. }
        | Event::Restart { tid, .. }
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

/// Sets the notifications `bits` for task `to`: a task that waits for a
/// message gets them at once, a task that has faulted never, and any other
/// when it next asks for a message.
fn signal(tasks: &mut [Task], to: usize, bits: u32) -> Effect {
    let Some(receiver) = tasks.get_mut(to) else {
        return Effect::Nothing;
    };
    match receiver.state {
        TaskState::Receiving(_) => {
            receiver.state = TaskState::Runnable;
            Effect::Notification { to, bits }
        }
        TaskState::Faulted => Effect::Nothing,
        _ => {
            receiver.pending |= bits;
            Effect::Nothing
        }
    }
}

/// The task that interrupt `line` belongs to, and the notifications that
/// it sets: what the first entry of the table for that line says.
fn owner(interrupts: &[Interrupt], line: u32) -> Option<(usize, u32)> {
    let entry = interrupts.iter().find(|entry| entry.line == line)?;
    Some((entry.owner, entry.bits))
}

/// Stops task `tid`, and does what its fault means: nothing more, the safe
/// state of the system, or notifications for its supervisor.
fn fault(tasks: &mut [Task], tid: usize) -> Effect {
    stop(tasks, tid);
    match tasks.get(tid).map(|task| task.on_fault) {
        Some(OnFault::Halt) => Effect::Halt,
        Some(OnFault::Report { to, bits }) if bits != 0 => signal(tasks, to, bits),
        _ => Effect::Nothing,
    }
}

/// What an event that comes from no task does to the tasks.
fn happen(tasks: &mut [Task], tables: Tables, event: &Event) -> Effect {
    let Event::Interrupt { line } = *event else {
        return Effect::Nothing;
    };
    match owner(tables.interrupts, line) {
        Some((to, bits)) if bits != 0 => signal(tasks, to, bits),
        _ => Effect::Nothing,
    }
}

/// What `event` does to the tasks, given that the task `tid` that it comes
/// from is runnable. Returns what else the shell is to do.
fn cause(tasks: &mut [Task], tables: Tables, tid: usize, event: Event) -> Effect {
    let Tables {
        channels,
        signals,
        interrupts,
        ..
    } = tables;
    let state = |tasks: &[Task], tid: usize| tasks.get(tid).map(|task| task.state);
    match event {
        Event::Timer | Event::Interrupt { .. } => Effect::Nothing,
        Event::Enable { line, .. } => {
            if owner(interrupts, line).is_some_and(|(owner, _)| owner == tid) {
                Effect::Enable { line }
            } else {
                fault(tasks, tid)
            }
        }
        Event::Sleep { wake_at, .. } => {
            set(tasks, tid, TaskState::Sleeping(wake_at));
            Effect::Nothing
        }
        Event::Fault { .. } => fault(tasks, tid),
        Event::Restart { task, .. } => {
            let supervised = |found: &&mut Task| matches!(found.on_fault, OnFault::Report { to, .. } if to == tid);
            match tasks.get_mut(task).filter(supervised) {
                // A task that has faulted starts anew, with no notification.
                // One that has used its budget up starts when its period is over.
                Some(found) if matches!(found.state, TaskState::Faulted) => {
                    found.state = if spent(found) {
                        TaskState::Sleeping(found.until)
                    } else {
                        TaskState::Runnable
                    };
                    found.pending = 0;
                    Effect::Restart { task }
                }
                Some(_) => Effect::Nothing,
                None => fault(tasks, tid),
            }
        }
        Event::Send { to, .. } => {
            let receiver = state(tasks, to).filter(|_| permitted(channels, tid, to));
            match receiver {
                // A task that waits for a message gets it at once.
                Some(TaskState::Receiving(_)) => {
                    set(tasks, to, TaskState::Runnable);
                    set(tasks, tid, TaskState::Awaiting(to));
                    Effect::Message { from: tid, to }
                }
                // A message to a task that has faulted fails at once.
                Some(TaskState::Faulted) => Effect::Nothing,
                Some(_) => {
                    set(tasks, tid, TaskState::Sending(to));
                    Effect::Nothing
                }
                None => fault(tasks, tid),
            }
        }
        Event::Receive { until, .. } => {
            // Notifications come before messages, and all at once.
            let pending = tasks
                .get_mut(tid)
                .map_or(0, |task| core::mem::take(&mut task.pending));
            if pending != 0 {
                return Effect::Notification {
                    to: tid,
                    bits: pending,
                };
            }
            let sender = tasks
                .iter()
                .enumerate()
                .filter(|(_, task)| matches!(task.state, TaskState::Sending(to) if to == tid))
                .min_by_key(|(from, task)| (task.priority, *from))
                .map(|(from, _)| from);
            match sender {
                Some(from) => {
                    set(tasks, from, TaskState::Awaiting(tid));
                    Effect::Message { from, to: tid }
                }
                None => {
                    set(tasks, tid, TaskState::Receiving(until));
                    Effect::Nothing
                }
            }
        }
        Event::Reply { to, .. } => {
            if matches!(state(tasks, to), Some(TaskState::Awaiting(of)) if of == tid) {
                set(tasks, to, TaskState::Runnable);
                Effect::Message { from: tid, to }
            } else {
                fault(tasks, tid)
            }
        }
        Event::Notify { to, bits, .. } => {
            if to < tasks.len() && bits != 0 && allowed(signals, tid, to, bits) {
                signal(tasks, to, bits)
            } else {
                fault(tasks, tid)
            }
        }
    }
}

/// What the processor does at time `now` while no task runs, when the
/// earliest wake-up time of the tasks is `due`: how deep it sleeps, and the
/// time to set the timer for.
///
/// No task can run again if none waits for a time, and none for a message
/// that an interrupt of its own can bring. Otherwise the processor sleeps in
/// the deepest state that every task that waits for a message allows and
/// from which it wakes in less than the time that is left, and the timer is
/// set early by the time that waking takes.
pub fn rest(
    tasks: &[Task],
    tables: Tables,
    due: Option<u64>,
    now: u64,
) -> (Option<usize>, Option<u64>) {
    let waits = |task: &Task| matches!(task.state, TaskState::Receiving(_));
    let brings = |interrupt: &Interrupt| tasks.get(interrupt.owner).is_some_and(waits);
    if due.is_none() && !tables.interrupts.iter().any(brings) {
        return (None, None);
    }
    let waiting = tasks.iter().filter(|task| waits(task));
    let limit = waiting.fold(usize::MAX, |least, task| least.min(task.depth));
    let left = due.map(|at| at.saturating_sub(now));
    let fits = |(index, state): &(usize, &SleepState)| {
        *index < limit && left.is_none_or(|left| state.wake < left)
    };
    let deepest = tables.sleeps.iter().enumerate().rfind(fits);
    let (depth, wake) = deepest.map_or((0, 0), |(index, state)| (index + 1, state.wake));
    (Some(depth), due.map(|at| at - wake))
}

/// The first part of a kernel entry: charges the task that ran since the
/// entry at `last`, and says what `event` is taken for. Whatever but the
/// interrupt of a device finds that task with nothing left of its budget is
/// the fault of that task.
pub fn bill(tasks: &mut [Task], event: Event, last: u64, now: u64) -> Event {
    let ran = pick_next(tasks);
    charge(tasks, last, now);
    let overdrawn = ran.filter(|&tid| tasks.get(tid).is_some_and(spent));
    match overdrawn {
        Some(tid) if !matches!(event, Event::Interrupt { .. }) => Event::Fault { tid },
        _ => event,
    }
}

/// What `event` does to the tasks, and what else the shell is to do. Only a
/// runnable task can cause an event; one in the name of any other task is
/// ignored.
pub fn apply(tasks: &mut [Task], tables: Tables, event: Event) -> Effect {
    let runs = |tid: usize| {
        tasks
            .get(tid)
            .is_some_and(|task| matches!(task.state, TaskState::Runnable))
    };
    match source(&event) {
        Some(tid) if runs(tid) => cause(tasks, tables, tid, event),
        Some(_) => Effect::Nothing,
        None => happen(tasks, tables, &event),
    }
}

/// The second part of a kernel entry: applies `event`, wakes the tasks that
/// are due at `now`, and decides what runs, when to wake up next for a task
/// that sleeps, how deep the processor sleeps if nothing runs, and what
/// else the shell is to do.
pub fn decide(tasks: &mut [Task], tables: Tables, event: Event, now: u64) -> Decision {
    let effect = apply(tasks, tables, event);
    wake_expired(tasks, now);
    let run = pick_next(tasks);
    let due = next_deadline(tasks);
    let (sleep, wake_at) = match run {
        Some(_) => (Some(0), due),
        None => rest(tasks, tables, due, now),
    };
    Decision {
        run,
        wake_at,
        sleep,
        effect,
    }
}

/// One kernel entry: both parts, and while a task runs, the timer also ends
/// its budget.
pub fn step(tasks: &mut [Task], tables: Tables, event: Event, last: u64, now: u64) -> Decision {
    let event = bill(tasks, event, last, now);
    let decision = decide(tasks, tables, event, now);
    let expiry = decision.run.and_then(|tid| expiry(tasks, tid, now));
    Decision {
        wake_at: decision.wake_at.into_iter().chain(expiry).min(),
        ..decision
    }
}

/// Whether a state is as every kernel entry at time `last` leaves it: `current`
/// is the task that the scheduler selects, no task sleeps until a time
/// before `last`, every task that waits for a task has a channel to it, and
/// none waits for a message although it has a notification.
pub fn consistent(tasks: &[Task], channels: &[Channel], current: Option<usize>, last: u64) -> bool {
    let settled = |wake_at| wake_at >= last;
    current == pick_next(tasks)
        && tasks.iter().filter_map(wake_time).all(settled)
        && waits_permitted(tasks, channels)
        && attentive(tasks)
}

/// The three numbers as which the kernel keeps a state between two entries.
pub fn stored(state: TaskState) -> (u8, u64, usize) {
    match state {
        TaskState::Runnable => (0x0F, 0, 0),
        TaskState::Sleeping(wake_at) => (0x33, wake_at, 0),
        TaskState::Faulted => (0x55, 0, 0),
        TaskState::Receiving(None) => (0x3C, 0, 0),
        TaskState::Receiving(Some(until)) => (0x69, until, 0),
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
    // What a fault means, the supervisor and the notifications for it.
    let policy = |task: &Task| match task.on_fault {
        OnFault::Stop => (0, 0, 0),
        OnFault::Halt => (1, 0, 0),
        OnFault::Report { to, bits } => (2, to, bits),
    };
    left.priority == right.priority
        && policy(left) == policy(right)
        && left.depth == right.depth
        && left.budget.map(|b| (b.ticks, b.period)) == right.budget.map(|b| (b.ticks, b.period))
        && (left.left, left.until) == (right.left, right.until)
        && stored(left.state) == stored(right.state)
        && left.pending == right.pending
}

/// Whether the shell is to do the same.
pub fn same_effect(left: &Effect, right: &Effect) -> bool {
    // What it is to do, the tasks that this names, and the notifications
    // or the interrupt line.
    let parts = |effect: &Effect| match *effect {
        Effect::Nothing => (0, 0, 0, 0),
        Effect::Message { from, to } => (1, from, to, 0),
        Effect::Notification { to, bits } => (2, 0, to, bits),
        Effect::Enable { line } => (3, 0, 0, line),
        Effect::Restart { task } => (4, 0, task, 0),
        Effect::Halt => (5, 0, 0, 0),
    };
    parts(left) == parts(right)
}

/// Whether two events are equal.
pub fn same_event(left: &Event, right: &Event) -> bool {
    // The kind of event, and the task and the time, the notifications or
    // the interrupt line that it names.
    let parts = |event: &Event| match *event {
        Event::Timer => (0, 0, 0),
        Event::Sleep { wake_at, .. } => (1, 0, wake_at),
        Event::Send { to, .. } => (2, to, 0),
        Event::Receive { until: None, .. } => (3, 0, 0),
        Event::Receive {
            until: Some(time), ..
        } => (10, 0, time),
        Event::Reply { to, .. } => (4, to, 0),
        Event::Fault { .. } => (5, 0, 0),
        Event::Notify { to, bits, .. } => (6, to, u64::from(bits)),
        Event::Enable { line, .. } => (7, 0, u64::from(line)),
        Event::Interrupt { line } => (8, 0, u64::from(line)),
        Event::Restart { task, .. } => (9, task, 0),
    };
    source(left) == source(right) && parts(left) == parts(right)
}

/// Who may send to whom, who may notify whom, which interrupt belongs to
/// whom, and the sleep states of the machine.
#[derive(Clone, Copy)]
pub struct Tables<'a> {
    /// The channels.
    pub channels: &'a [Channel],
    /// The signals.
    pub signals: &'a [Signal],
    /// The interrupts.
    pub interrupts: &'a [Interrupt],
    /// The sleep states.
    pub sleeps: &'a [SleepState],
}

/// Runs the core and the model on the same input and names the first
/// function whose results differ.
///
/// `event` is called twice, because the core's events cannot be copied.
pub fn compare(
    tasks: &[Task],
    tables: Tables,
    event: impl Fn() -> Event,
    last: u64,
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
    if !agree_on_rest(tasks, tables, next_deadline(tasks), now) {
        return Err("rest");
    }
    if !agree_on_bill(tasks, &event, last, now) {
        return Err("bill");
    }
    if !agree_on_expiry(tasks, now) {
        return Err("expiry");
    }
    if !agree_on_step(tasks, tables, event, last, now) {
        return Err("step");
    }
    if !agree_on_consistent(tasks, tables.channels, now) {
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

fn agree_on_bill(tasks: &[Task], event: impl Fn() -> Event, last: u64, now: u64) -> bool {
    on_two_copies(tasks, |core_tasks, model_tasks| {
        let taken = kernel::bill(core_tasks, event(), last, now);
        same_event(&taken, &bill(model_tasks, event(), last, now))
    })
}

/// For every task that could be the one that runs.
fn agree_on_expiry(tasks: &[Task], now: u64) -> bool {
    (0..=tasks.len()).all(|tid| budget::expiry(tasks, tid, now) == expiry(tasks, tid, now))
}

fn agree_on_rest(tasks: &[Task], tables: Tables, due: Option<u64>, now: u64) -> bool {
    idle::rest(tasks, tables.interrupts, tables.sleeps, due, now) == rest(tasks, tables, due, now)
}

/// Only model-checked: the enumerated cases compare a whole kernel entry,
/// of which this is the first half of the second part. The event must also
/// leave the waits in order, if it found them so.
#[cfg(kani)]
fn agree_on_apply(tasks: &[Task], tables: Tables, event: impl Fn() -> Event) -> bool {
    let Tables {
        channels,
        signals,
        interrupts,
        ..
    } = tables;
    on_two_copies(tasks, |core_tasks, model_tasks| {
        let effect = kernel::apply(core_tasks, channels, signals, interrupts, event());
        same_effect(&effect, &apply(model_tasks, tables, event()))
            && (waits_in_order(core_tasks, channels) || !waits_in_order(tasks, channels))
    })
}

/// Only model-checked: the enumerated cases compare a whole kernel entry,
/// of which this is the second part.
#[cfg(kani)]
fn agree_on_decide(tasks: &[Task], tables: Tables, event: impl Fn() -> Event, now: u64) -> bool {
    let Tables {
        channels,
        signals,
        interrupts,
        sleeps,
    } = tables;
    on_two_copies(tasks, |core_tasks, model_tasks| {
        let decided = kernel::decide(
            core_tasks,
            channels,
            signals,
            interrupts,
            sleeps,
            event(),
            now,
        );
        let expected = decide(model_tasks, tables, event(), now);
        same_decision(&decided, &expected)
            && leaves_consistent(tasks, core_tasks, channels, decided.run, now)
    })
}

/// Whether the two decisions are the same.
fn same_decision(decided: &Decision, expected: &Decision) -> bool {
    decided.run == expected.run
        && decided.wake_at == expected.wake_at
        && decided.sleep == expected.sleep
        && same_effect(&decided.effect, &expected.effect)
}

/// The core must also accept the state `left` that it has just left, if it
/// started from a state `found` in which the waits were in order.
fn leaves_consistent(
    found: &[Task],
    left: &[Task],
    channels: &[Channel],
    run: Option<usize>,
    now: u64,
) -> bool {
    kernel::consistent(left, channels, run, now) || !waits_in_order(found, channels)
}

/// Whether nobody waits without a channel, or for a message with a
/// notification: the part of a consistent state that the second half of a
/// kernel entry does not bring about, but finds and keeps.
fn waits_in_order(tasks: &[Task], channels: &[Channel]) -> bool {
    waits_permitted(tasks, channels) && attentive(tasks)
}

fn agree_on_step(
    tasks: &[Task],
    tables: Tables,
    event: impl Fn() -> Event,
    last: u64,
    now: u64,
) -> bool {
    let Tables {
        channels,
        signals,
        interrupts,
        sleeps,
    } = tables;
    on_two_copies(tasks, |core_tasks, model_tasks| {
        let decided = kernel::step(
            core_tasks,
            channels,
            signals,
            interrupts,
            sleeps,
            event(),
            last,
            now,
        );
        let expected = step(model_tasks, tables, event(), last, now);
        same_decision(&decided, &expected)
            && leaves_consistent(tasks, core_tasks, channels, decided.run, now)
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
    on_fault: OnFault::Stop,
    depth: 0,
    budget: None,
    left: 0,
    until: 0,
    state: TaskState::Faulted,
    pending: 0,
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
            2 => TaskState::Receiving(kani::any()),
            3 => TaskState::Sending(kani::any()),
            4 => TaskState::Awaiting(kani::any()),
            _ => TaskState::Sleeping(kani::any()),
        }
    }

    pub(crate) fn any_policy() -> OnFault {
        match kani::any::<u8>() {
            0 => OnFault::Stop,
            1 => OnFault::Halt,
            _ => OnFault::Report {
                to: kani::any(),
                bits: kani::any(),
            },
        }
    }

    fn any_table() -> [Task; exhaustive::MAX_TASKS] {
        core::array::from_fn(|_| Task {
            priority: kani::any(),
            on_fault: any_policy(),
            depth: kani::any(),
            budget: any_budget(),
            left: kani::any(),
            until: kani::any(),
            state: any_state(),
            pending: kani::any(),
        })
    }

    pub(crate) fn any_budget() -> Option<Budget> {
        kani::any::<bool>().then(|| Budget {
            ticks: kani::any(),
            period: kani::any(),
        })
    }

    /// Up to two signals between any tasks.
    fn any_signals() -> ([Signal; 2], usize) {
        let signals = core::array::from_fn(|_| Signal {
            from: kani::any(),
            to: kani::any(),
            bits: kani::any(),
        });
        (signals, kani::any_where(|count| *count <= 2))
    }

    /// Up to two interrupts of any tasks.
    fn any_interrupts() -> ([Interrupt; 2], usize) {
        let interrupts = core::array::from_fn(|_| Interrupt {
            line: kani::any(),
            owner: kani::any(),
            bits: kani::any(),
        });
        (interrupts, kani::any_where(|count| *count <= 2))
    }

    /// Up to `N` sleep states from which waking takes any time.
    fn any_sleeps<const N: usize>() -> ([SleepState; N], usize) {
        let sleeps = core::array::from_fn(|_| SleepState { wake: kani::any() });
        (sleeps, kani::any_where(|count| *count <= N))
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

    // MODEL-CHECKS: REQ-BUD-001
    // MODEL-CHECKS: REQ-BUD-002
    #[kani::proof]
    #[kani::unwind(5)]
    fn bill_agrees_with_model() {
        let (table, last, now) = (any_table(), kani::any(), kani::any());
        let (kind, tid, to, word, time) = kani::any::<(u8, usize, usize, u32, u64)>();
        let event = || match kind {
            0 => Event::Timer,
            1 => Event::Interrupt { line: word },
            2 => Event::Sleep { tid, wake_at: time },
            3 => Event::Fault { tid },
            4 => Event::Send { tid, to },
            5 => Event::Receive { tid, until: None },
            6 => Event::Reply { tid, to },
            9 => Event::Receive {
                tid,
                until: Some(time),
            },
            7 => Event::Notify {
                tid,
                to,
                bits: word,
            },
            8 => Event::Enable { tid, line: word },
            _ => Event::Restart { tid, task: to },
        };
        for len in 0..=table.len() {
            assert!(agree_on_bill(&table[..len], event, last, now));
        }
    }

    // MODEL-CHECKS: REQ-BUD-003
    #[kani::proof]
    #[kani::unwind(5)]
    fn expiry_agrees_with_model() {
        let (table, now) = (any_table(), kani::any());
        for len in 0..=table.len() {
            assert!(agree_on_expiry(&table[..len], now));
        }
    }

    // MODEL-CHECKS: REQ-SLP-001
    // MODEL-CHECKS: REQ-SLP-002
    // MODEL-CHECKS: REQ-SLP-003
    #[kani::proof]
    #[kani::unwind(5)]
    fn rest_agrees_with_model() {
        let (table, due, now) = (any_table(), kani::any(), kani::any());
        let (interrupts, interrupt_count) = any_interrupts();
        let (sleeps, sleep_count) = any_sleeps::<2>();
        let tables = Tables {
            channels: &[],
            signals: &[],
            interrupts: &interrupts[..interrupt_count],
            sleeps: &sleeps[..sleep_count],
        };
        for len in 0..=table.len() {
            assert!(agree_on_rest(&table[..len], tables, due, now));
        }
    }

    /// The core and the model agree on the second part of a kernel entry
    /// once its event is applied: which tasks it wakes, what it decides,
    /// and that the core accepts the state that it leaves. The event is the
    /// timer, which does nothing to the tasks, and the table is any table,
    /// so also any that another event leaves: `apply_agrees` checks what
    /// the other events do.
    ///
    /// The machine has at most one sleep state here: `rest_agrees_with_model`
    /// checks the choice between two, and here it is checked that a kernel
    /// entry asks for that choice and passes it on.
    // MODEL-CHECKS: REQ-KRN-002
    // MODEL-CHECKS: REQ-FLT-001
    // MODEL-CHECKS: REQ-SLP-001
    // MODEL-CHECKS: REQ-SLP-002
    // MODEL-CHECKS: REQ-SLP-003
    // MODEL-CHECKS: REQ-IPC-006
    #[kani::proof]
    #[kani::unwind(5)]
    fn decide_agrees_with_model() {
        let (table, now) = (any_table().map(without_budget), kani::any());
        let (channels, count) = any_channels();
        let (interrupts, interrupt_count) = any_interrupts();
        let (sleeps, sleep_count) = any_sleeps::<1>();
        let tables = Tables {
            channels: &channels[..count],
            signals: &[],
            interrupts: &interrupts[..interrupt_count],
            sleeps: &sleeps[..sleep_count],
        };
        for len in 0..=table.len() {
            assert!(agree_on_decide(&table[..len], tables, || Event::Timer, now));
        }
    }

    /// The core and the model agree on what an event does: the event that
    /// `event` makes of any task, any other task, any notifications or
    /// interrupt line, and any time.
    ///
    /// A kernel entry is model-checked in its four parts: who pays and what
    /// the event is taken for (`bill_agrees_with_model`), what the event
    /// does (here), what is decided then (`decide_agrees_with_model`), and
    /// when a budget ends (`expiry_agrees_with_model`). In one piece it
    /// takes the solver many times as long and twice the memory, because
    /// every event is then followed through every decision. That the lines
    /// which put the parts together are right is proven, and tested with
    /// the enumerated and the random cases.
    ///
    /// Each kind of event has a harness of its own: together they take the
    /// solver less time than one harness for all, and they can be checked
    /// side by side.
    fn apply_agrees(event: impl Fn(usize, usize, u32, u64) -> Event) {
        apply_agrees_for(any_table().map(without_budget), event);
    }

    /// A task with no budget. Of all that the second part of a kernel entry
    /// does, only a restart looks at a budget, and tables whose budgets
    /// nothing looks at take the solver twice as long.
    fn without_budget(task: Task) -> Task {
        Task {
            budget: None,
            left: 0,
            until: 0,
            ..task
        }
    }

    fn apply_agrees_for(
        table: [Task; exhaustive::MAX_TASKS],
        event: impl Fn(usize, usize, u32, u64) -> Event,
    ) {
        let (channels, count) = any_channels();
        let (signals, signal_count) = any_signals();
        let (interrupts, interrupt_count) = any_interrupts();
        let tables = Tables {
            channels: &channels[..count],
            signals: &signals[..signal_count],
            interrupts: &interrupts[..interrupt_count],
            sleeps: &[],
        };
        let (tid, to, word, time) = kani::any();
        let event = || event(tid, to, word, time);
        for len in 0..=table.len() {
            assert!(agree_on_apply(&table[..len], tables, event));
        }
    }

    // MODEL-CHECKS: REQ-KRN-002
    // MODEL-CHECKS: REQ-FLT-001
    #[kani::proof]
    #[kani::unwind(5)]
    fn apply_agrees_with_model_on_a_sleep() {
        apply_agrees(|tid, _, _, wake_at| Event::Sleep { tid, wake_at });
    }

    // MODEL-CHECKS: REQ-KRN-002
    // MODEL-CHECKS: REQ-FLT-001
    // MODEL-CHECKS: REQ-IPC-003
    // MODEL-CHECKS: REQ-SUP-001
    #[kani::proof]
    #[kani::unwind(5)]
    fn apply_agrees_with_model_on_a_fault() {
        apply_agrees(|tid, _, _, _| Event::Fault { tid });
    }

    // MODEL-CHECKS: REQ-KRN-002
    // MODEL-CHECKS: REQ-FLT-001
    // MODEL-CHECKS: REQ-IPC-001
    // MODEL-CHECKS: REQ-IPC-003
    // MODEL-CHECKS: REQ-SUP-001
    #[kani::proof]
    #[kani::unwind(5)]
    fn apply_agrees_with_model_on_a_message_sent() {
        apply_agrees(|tid, to, _, _| Event::Send { tid, to });
    }

    // MODEL-CHECKS: REQ-KRN-002
    // MODEL-CHECKS: REQ-FLT-001
    // MODEL-CHECKS: REQ-IPC-001
    // MODEL-CHECKS: REQ-IPC-006
    // MODEL-CHECKS: REQ-NTF-002
    #[kani::proof]
    #[kani::unwind(5)]
    fn apply_agrees_with_model_on_a_message_asked_for() {
        // With a time limit, and without.
        let limited: bool = kani::any();
        apply_agrees(move |tid, _, _, time| Event::Receive {
            tid,
            until: limited.then_some(time),
        });
    }

    // MODEL-CHECKS: REQ-KRN-002
    // MODEL-CHECKS: REQ-FLT-001
    // MODEL-CHECKS: REQ-IPC-002
    // MODEL-CHECKS: REQ-SUP-001
    #[kani::proof]
    #[kani::unwind(5)]
    fn apply_agrees_with_model_on_an_answer() {
        apply_agrees(|tid, to, _, _| Event::Reply { tid, to });
    }

    // MODEL-CHECKS: REQ-KRN-002
    // MODEL-CHECKS: REQ-FLT-001
    // MODEL-CHECKS: REQ-NTF-001
    // MODEL-CHECKS: REQ-SUP-001
    #[kani::proof]
    #[kani::unwind(5)]
    fn apply_agrees_with_model_on_a_notification() {
        apply_agrees(|tid, to, bits, _| Event::Notify { tid, to, bits });
    }

    // MODEL-CHECKS: REQ-KRN-002
    // MODEL-CHECKS: REQ-FLT-001
    // MODEL-CHECKS: REQ-IRQ-001
    #[kani::proof]
    #[kani::unwind(5)]
    fn apply_agrees_with_model_on_an_interrupt() {
        apply_agrees(|_, _, line, _| Event::Interrupt { line });
    }

    // MODEL-CHECKS: REQ-KRN-002
    // MODEL-CHECKS: REQ-FLT-001
    // MODEL-CHECKS: REQ-IRQ-002
    // MODEL-CHECKS: REQ-SUP-001
    #[kani::proof]
    #[kani::unwind(5)]
    fn apply_agrees_with_model_on_an_interrupt_let_through() {
        apply_agrees(|tid, _, line, _| Event::Enable { tid, line });
    }

    // MODEL-CHECKS: REQ-KRN-002
    // MODEL-CHECKS: REQ-FLT-001
    // MODEL-CHECKS: REQ-SUP-001
    // MODEL-CHECKS: REQ-SUP-002
    // MODEL-CHECKS: REQ-BUD-004
    #[kani::proof]
    #[kani::unwind(5)]
    fn apply_agrees_with_model_on_a_restart() {
        apply_agrees_for(any_table(), |tid, task, _, _| Event::Restart { tid, task });
    }

    // MODEL-CHECKS: REQ-KRN-003
    // MODEL-CHECKS: REQ-NTF-003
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
        let (tid, number, partner, bits, time) = kani::any();
        let decoded = kernel::syscall(tid, number, partner, bits, time);
        assert!(same_event(
            &decoded,
            &syscall(tid, number, partner, bits, time)
        ));
    }
}
