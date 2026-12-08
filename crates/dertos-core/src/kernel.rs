//! The kernel as a state machine: an event goes in, a decision comes out.
//!
//! Every entry into the kernel, whether a system call, a fault or the timer,
//! is one call to [`step`]. The shell then does what the returned
//! [`Decision`] says and nothing else.

use crate::budget::{charge, expiry, overdrawn};
use crate::config::{Channel, Interrupt, OnFault, Signal, SleepState};
use crate::idle::rest;
use crate::sched::{most_urgent, pick_next};
use crate::task::{Task, TaskState};
use crate::timer::{next_deadline, wake_expired, wake_time};

/// System call number: sleep until the time given as argument.
pub const SYS_SLEEP_UNTIL: u32 = 0;
/// System call number: send a message to a task and wait for its answer.
pub const SYS_SEND: u32 = 1;
/// System call number: wait for a message.
pub const SYS_RECEIVE: u32 = 2;
/// System call number: answer a message.
pub const SYS_REPLY: u32 = 3;
/// System call number: notify a task.
pub const SYS_NOTIFY: u32 = 4;
/// System call number: let an interrupt of the calling task through again.
pub const SYS_ENABLE: u32 = 5;
/// System call number: restart a task that has faulted.
pub const SYS_RESTART: u32 = 6;
/// System call number: wait for a message, but no longer than until a time.
pub const SYS_RECEIVE_UNTIL: u32 = 7;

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
    /// A task sends a message to task `to` and waits for the answer.
    Send {
        /// The task that sends.
        tid: usize,
        /// The task that is to receive and answer.
        to: usize,
    },
    /// A task waits for a message, and for no longer than until the time
    /// `until`, if that is one.
    Receive {
        /// The task that waits.
        tid: usize,
        /// When to make it runnable again without a message.
        until: Option<u64>,
    },
    /// A task answers the message of task `to`.
    Reply {
        /// The task that answers.
        tid: usize,
        /// The task that waits for the answer.
        to: usize,
    },
    /// A task sets the notifications `bits` for task `to`, and continues.
    Notify {
        /// The task that notifies.
        tid: usize,
        /// The task that is notified.
        to: usize,
        /// The notifications to set: one bit each.
        bits: u32,
    },
    /// A task has dealt with the interrupt `line`, which is its own, and
    /// asks for it to be let through again.
    Enable {
        /// The task that asks.
        tid: usize,
        /// The interrupt line.
        line: u32,
    },
    /// A task restarts task `task`, whose supervisor it is.
    Restart {
        /// The task that asks.
        tid: usize,
        /// The task to restart.
        task: usize,
    },
    /// A task faulted or made an invalid request.
    Fault {
        /// The task at fault.
        tid: usize,
    },
    /// A device raised the interrupt `line`. The shell holds the line back
    /// until its task asks for it again.
    Interrupt {
        /// The interrupt line.
        line: u32,
    },
    /// The timer fired.
    Timer,
}

/// What the shell must do after an event.
pub struct Decision {
    /// The task to run, or `None` to idle.
    pub run: Option<usize>,
    /// The time to set the timer for, at which the kernel must be entered
    /// again with [`Event::Timer`], or `None` if there is no such time.
    /// While a task runs it is the earliest wake-up time of the tasks, or
    /// the time by which the task has used its budget up or its period
    /// ends, if that is earlier. While none runs, it is the earliest
    /// wake-up time less the time that the processor takes to wake from
    /// its sleep.
    pub wake_at: Option<u64>,
    /// How deep the processor sleeps while no task runs: 0 is waiting with
    /// everything else on, and `k` the sleep state of that number. `None`
    /// if no task can run again.
    pub sleep: Option<usize>,
    /// What else to do before anything runs.
    pub effect: Effect,
}

/// What the shell does at the end of a kernel entry, besides running a
/// task and setting the timer: it hands something to a task, lets an
/// interrupt through again, starts a task anew, or stops the system.
#[cfg_attr(test, derive(Debug, PartialEq))]
pub enum Effect {
    /// Nothing.
    Nothing,
    /// The message of task `from`, to task `to`.
    Message {
        /// The task whose message it is.
        from: usize,
        /// The task that gets it.
        to: usize,
    },
    /// The notifications `bits`, to task `to`, which waited for a message.
    Notification {
        /// The task that gets them.
        to: usize,
        /// The notifications: one bit each, and at least one.
        bits: u32,
    },
    /// The interrupt `line` is let through again.
    Enable {
        /// The interrupt line.
        line: u32,
    },
    /// Task `task` starts anew: with the registers that it had when the
    /// system started.
    Restart {
        /// The task that starts anew.
        task: usize,
    },
    /// The system goes to its safe state: a task has faulted whose fault
    /// means that.
    Halt,
}

/// Turns a system call made by task `tid` into an event. `partner` is the
/// task that the call names, to notify or to restart, and `time` the time.
/// `word` is the notifications that it names, or the interrupt line.
///
/// An unknown system call number is a fault of the calling task.
///
/// Proven in `proofs/DeRTOS/Proofs/Kernel.lean`.
// IMPLEMENTS: REQ-SYS-001
// IMPLEMENTS: REQ-KRN-001
pub fn syscall(tid: usize, number: u32, partner: usize, word: u32, time: u64) -> Event {
    if number == SYS_SLEEP_UNTIL {
        Event::Sleep { tid, wake_at: time }
    } else if number == SYS_SEND {
        Event::Send { tid, to: partner }
    } else if number == SYS_RECEIVE {
        Event::Receive { tid, until: None }
    } else if number == SYS_RECEIVE_UNTIL {
        Event::Receive {
            tid,
            until: Some(time),
        }
    } else if number == SYS_REPLY {
        Event::Reply { tid, to: partner }
    } else if number == SYS_NOTIFY {
        Event::Notify {
            tid,
            to: partner,
            bits: word,
        }
    } else if number == SYS_ENABLE {
        Event::Enable { tid, line: word }
    } else if number == SYS_RESTART {
        Event::Restart { tid, task: partner }
    } else {
        Event::Fault { tid }
    }
}

/// Handles one event at kernel time `now`. `last` is the time of the entry
/// before, since when the task has run that the scheduler selected then.
///
/// A kernel entry is three steps. The task that ran pays for its time, and
/// what the event is taken for is decided ([`bill`]). The event is applied
/// and the kernel decides what is next ([`decide`]). And while a task with
/// a budget runs, the timer comes no later than the end of that budget.
///
/// `channels` says who may send to whom, `signals` who may notify whom,
/// `interrupts` which interrupt belongs to which task, and `sleeps` which
/// sleep states the machine has.
///
/// Proven in `proofs/DeRTOS/Proofs/Kernel.lean`.
#[expect(
    clippy::too_many_arguments,
    reason = "five tables and three values, each of which the proofs speak of by its name"
)]
// IMPLEMENTS: REQ-KRN-002
// IMPLEMENTS: REQ-BUD-003
// IMPLEMENTS: REQ-KRN-001
pub fn step(
    tasks: &mut [Task],
    channels: &[Channel],
    signals: &[Signal],
    interrupts: &[Interrupt],
    sleeps: &[SleepState],
    event: Event,
    last: u64,
    now: u64,
) -> Decision {
    let event = bill(tasks, event, last, now);
    let Decision {
        run,
        wake_at,
        sleep,
        effect,
    } = decide(tasks, channels, signals, interrupts, sleeps, event, now);
    let wake_at = match run {
        Some(tid) => sooner(wake_at, expiry(tasks, tid, now)),
        None => wake_at,
    };
    Decision {
        run,
        wake_at,
        sleep,
        effect,
    }
}

/// Charges the task that has run since the kernel entry at `last` for the
/// time until `now`, if it has a budget, and says what `event` is taken
/// for: for the fault of that task if it has nothing left, unless a device
/// has caused it.
///
/// The task that has run is the one that the scheduler selects in the table
/// as it is found.
// IMPLEMENTS: REQ-BUD-001
// IMPLEMENTS: REQ-BUD-002
// IMPLEMENTS: REQ-KRN-001
pub fn bill(tasks: &mut [Task], event: Event, last: u64, now: u64) -> Event {
    let ran = pick_next(tasks);
    charge(tasks, ran, last, now);
    overrun(tasks, ran, event)
}

/// Applies `event` to the task table, wakes every task that waits for a
/// time which has come at `now`, and decides which task runs next, when the timer must
/// fire for a task that sleeps, how deep the processor sleeps if no task
/// runs, and what else the shell does.
///
/// Only a runnable task can cause an event, so an event in the name of a
/// task that waits, has faulted or is outside the table is ignored. This is
/// what keeps a faulted task from running again, until its supervisor
/// restarts it.
// IMPLEMENTS: REQ-KRN-002
// IMPLEMENTS: REQ-FLT-001
// IMPLEMENTS: REQ-IPC-001
// IMPLEMENTS: REQ-IPC-002
// IMPLEMENTS: REQ-IPC-003
// IMPLEMENTS: REQ-IPC-006
// IMPLEMENTS: REQ-NTF-001
// IMPLEMENTS: REQ-NTF-002
// IMPLEMENTS: REQ-IRQ-001
// IMPLEMENTS: REQ-IRQ-002
// IMPLEMENTS: REQ-SUP-001
// IMPLEMENTS: REQ-SUP-002
// IMPLEMENTS: REQ-SLP-001
// IMPLEMENTS: REQ-SLP-002
// IMPLEMENTS: REQ-SLP-003
// IMPLEMENTS: REQ-BUD-004
// IMPLEMENTS: REQ-KRN-001
pub fn decide(
    tasks: &mut [Task],
    channels: &[Channel],
    signals: &[Signal],
    interrupts: &[Interrupt],
    sleeps: &[SleepState],
    event: Event,
    now: u64,
) -> Decision {
    let effect = apply(tasks, channels, signals, interrupts, event);
    wake_expired(tasks, now);
    let run = pick_next(tasks);
    let due = next_deadline(tasks);
    let (sleep, wake_at) = match run {
        Some(_) => (Some(0), due),
        None => rest(tasks, interrupts, sleeps, due, now),
    };
    Decision {
        run,
        wake_at,
        sleep,
        effect,
    }
}

/// The earlier of two times, of which either may be none.
fn sooner(a: Option<u64>, b: Option<u64>) -> Option<u64> {
    match (a, b) {
        (Some(first), Some(second)) => Some(if second < first { second } else { first }),
        (Some(_), None) => a,
        (None, _) => b,
    }
}

/// What the kernel takes `event` for when task `ran` has run until now. If
/// that task has a budget and nothing left of it, the event is its fault,
/// whether it is the timer or a call of the task: it has run on with
/// nothing left, and no call lets it run further. Only the interrupt of a
/// device, which the task has not caused, is still what it is.
fn overrun(tasks: &[Task], ran: Option<usize>, event: Event) -> Event {
    match (event, ran) {
        (Event::Interrupt { line }, _) => Event::Interrupt { line },
        (event, Some(tid)) => {
            if overdrawn(tasks, tid) {
                Event::Fault { tid }
            } else {
                event
            }
        }
        (event, None) => event,
    }
}

/// Applies an event to the task table. Returns what else it has the shell
/// do. The first half of [`decide`], and public so that it can be compared
/// with the reference model on its own.
///
/// Proven in `proofs/DeRTOS/Proofs/Kernel.lean`.
// IMPLEMENTS: REQ-KRN-001
pub fn apply(
    tasks: &mut [Task],
    channels: &[Channel],
    signals: &[Signal],
    interrupts: &[Interrupt],
    event: Event,
) -> Effect {
    match event {
        Event::Sleep { tid, wake_at } => {
            if runnable(tasks, tid) {
                tasks[tid].state = TaskState::Sleeping(wake_at);
            }
            Effect::Nothing
        }
        Event::Send { tid, to } => {
            if runnable(tasks, tid) {
                send(tasks, channels, tid, to)
            } else {
                Effect::Nothing
            }
        }
        Event::Receive { tid, until } => {
            if runnable(tasks, tid) {
                receive(tasks, tid, until)
            } else {
                Effect::Nothing
            }
        }
        Event::Reply { tid, to } => {
            if runnable(tasks, tid) {
                reply(tasks, tid, to)
            } else {
                Effect::Nothing
            }
        }
        Event::Notify { tid, to, bits } => {
            if runnable(tasks, tid) {
                notify(tasks, signals, tid, to, bits)
            } else {
                Effect::Nothing
            }
        }
        Event::Enable { tid, line } => {
            if runnable(tasks, tid) {
                enable(tasks, interrupts, tid, line)
            } else {
                Effect::Nothing
            }
        }
        Event::Restart { tid, task: target } => {
            if runnable(tasks, tid) {
                restart(tasks, tid, target)
            } else {
                Effect::Nothing
            }
        }
        Event::Fault { tid } => {
            if runnable(tasks, tid) {
                fault(tasks, tid)
            } else {
                Effect::Nothing
            }
        }
        Event::Interrupt { line } => interrupt(tasks, interrupts, line),
        Event::Timer => Effect::Nothing,
    }
}

/// Whether task `tid` exists and is runnable.
fn runnable(tasks: &[Task], tid: usize) -> bool {
    if tid < tasks.len() {
        matches!(tasks[tid].state, TaskState::Runnable)
    } else {
        false
    }
}

/// Whether there is a channel from task `from` to task `to`.
fn permitted(channels: &[Channel], from: usize, to: usize) -> bool {
    let mut found = false;
    let mut i: usize = 0;
    while i < channels.len() {
        let channel = channels[i];
        if channel.from == from && channel.to == to {
            found = true;
        }
        i += 1;
    }
    found
}

/// Whether a signal lets task `from` set all of the notifications `bits`
/// for task `to`.
fn allowed(signals: &[Signal], from: usize, to: usize, bits: u32) -> bool {
    let mut found = false;
    let mut i: usize = 0;
    while i < signals.len() {
        let signal = signals[i];
        if signal.from == from && signal.to == to && bits & signal.bits == bits {
            found = true;
        }
        i += 1;
    }
    found
}

/// What the table says about interrupt `line`: its first entry for that
/// line.
fn entry_of(interrupts: &[Interrupt], line: u32) -> Option<Interrupt> {
    let mut found = None;
    let mut i: usize = 0;
    while i < interrupts.len() {
        let entry = interrupts[i];
        if entry.line == line {
            found = match found {
                None => Some(entry),
                Some(first) => Some(first),
            };
        }
        i += 1;
    }
    found
}

/// The task that a task in `state` waits for, if it waits for one.
fn partner(state: TaskState) -> Option<usize> {
    match state {
        TaskState::Sending(to) => Some(to),
        TaskState::Awaiting(to) => Some(to),
        _ => None,
    }
}

/// Stops the runnable task `tid`. Every task that waits for it continues;
/// the message of such a task has failed. Then what its fault means is
/// done.
fn fault(tasks: &mut [Task], tid: usize) -> Effect {
    tasks[tid].state = TaskState::Faulted;
    release(tasks, tid);
    report(tasks, tid)
}

/// What the fault of task `tid` means: nothing more, the safe state of the
/// system, or notifications for its supervisor. A supervisor that does not
/// exist, or no notification, is nothing more.
fn report(tasks: &mut [Task], tid: usize) -> Effect {
    let policy = tasks[tid].on_fault;
    match policy {
        OnFault::Stop => Effect::Nothing,
        OnFault::Halt => Effect::Halt,
        OnFault::Report { to, bits } => {
            if to < tasks.len() && bits != 0 {
                set(tasks, to, bits)
            } else {
                Effect::Nothing
            }
        }
    }
}

/// Makes every task runnable that waits for task `tid`.
fn release(tasks: &mut [Task], tid: usize) {
    let mut i: usize = 0;
    while i < tasks.len() {
        let state = tasks[i].state;
        if let Some(to) = partner(state)
            && to == tid
        {
            tasks[i].state = TaskState::Runnable;
        }
        i += 1;
    }
}

/// The runnable task `tid` sends a message to task `to`.
///
/// If `to` waits for a message, it gets this one and continues. If it has
/// faulted, the message fails and the sender continues. Otherwise the
/// sender waits until `to` takes the message. A task that sends where it has
/// no channel to is stopped.
fn send(tasks: &mut [Task], channels: &[Channel], tid: usize, to: usize) -> Effect {
    if to < tasks.len() && permitted(channels, tid, to) {
        let state = tasks[to].state;
        match state {
            TaskState::Receiving(_) => {
                tasks[to].state = TaskState::Runnable;
                tasks[tid].state = TaskState::Awaiting(to);
                Effect::Message { from: tid, to }
            }
            TaskState::Faulted => Effect::Nothing,
            _ => {
                tasks[tid].state = TaskState::Sending(to);
                Effect::Nothing
            }
        }
    } else {
        fault(tasks, tid)
    }
}

/// The runnable task `tid` asks for a message. If it has notifications
/// that it has not taken, it gets those, all at once. If not, it gets the
/// message of the most urgent task that has sent it one, and waits if
/// there is none: until the time `until`, if that is one.
fn receive(tasks: &mut [Task], tid: usize, until: Option<u64>) -> Effect {
    let bits = tasks[tid].pending;
    if bits != 0 {
        tasks[tid].pending = 0;
        Effect::Notification { to: tid, bits }
    } else {
        match most_urgent(tasks, Some(tid)) {
            Some(from) => {
                tasks[from].state = TaskState::Awaiting(tid);
                Effect::Message { from, to: tid }
            }
            None => {
                tasks[tid].state = TaskState::Receiving(until);
                Effect::Nothing
            }
        }
    }
}

/// The runnable task `tid` answers task `to`, which continues. A task that
/// answers a task that does not wait for its answer is stopped.
fn reply(tasks: &mut [Task], tid: usize, to: usize) -> Effect {
    if awaits(tasks, to, tid) {
        tasks[to].state = TaskState::Runnable;
        Effect::Message { from: tid, to }
    } else {
        fault(tasks, tid)
    }
}

/// The runnable task `tid` sets the notifications `bits` for task `to`, and
/// continues.
///
/// If `to` waits for a message, it gets them and continues. If it has
/// faulted, nothing happens. Otherwise they are kept until it asks for a
/// message. A task that sets notifications that no signal lets it set, or
/// none at all, is stopped.
fn notify(tasks: &mut [Task], signals: &[Signal], tid: usize, to: usize, bits: u32) -> Effect {
    if to < tasks.len() && bits != 0 && allowed(signals, tid, to, bits) {
        set(tasks, to, bits)
    } else {
        fault(tasks, tid)
    }
}

/// Sets the notifications `bits`, of which there is at least one, for the
/// task `to`, which exists.
fn set(tasks: &mut [Task], to: usize, bits: u32) -> Effect {
    let state = tasks[to].state;
    match state {
        TaskState::Receiving(_) => {
            tasks[to].state = TaskState::Runnable;
            Effect::Notification { to, bits }
        }
        TaskState::Faulted => Effect::Nothing,
        _ => {
            tasks[to].pending |= bits;
            Effect::Nothing
        }
    }
}

/// A device has raised interrupt `line`: the task that the line belongs to
/// is notified, as the table says. A line that belongs to no task changes
/// nothing.
fn interrupt(tasks: &mut [Task], interrupts: &[Interrupt], line: u32) -> Effect {
    match entry_of(interrupts, line) {
        Some(entry) => {
            if entry.owner < tasks.len() && entry.bits != 0 {
                set(tasks, entry.owner, entry.bits)
            } else {
                Effect::Nothing
            }
        }
        None => Effect::Nothing,
    }
}

/// The runnable task `tid` asks for interrupt `line` to be let through
/// again. A task that asks for a line that is not its own is stopped.
fn enable(tasks: &mut [Task], interrupts: &[Interrupt], tid: usize, line: u32) -> Effect {
    if owns(interrupts, tid, line) {
        Effect::Enable { line }
    } else {
        fault(tasks, tid)
    }
}

/// The runnable task `tid` restarts task `target`, which has faulted: it
/// is runnable again, with no notification kept for it, or sleeps until
/// its period is over if it has used its budget up. A task that has not
/// faulted is left alone. A task that restarts a task whose supervisor
/// it is not is stopped.
fn restart(tasks: &mut [Task], tid: usize, target: usize) -> Effect {
    if supervises(tasks, tid, target) {
        let state = tasks[target].state;
        match state {
            TaskState::Faulted => {
                // With nothing left of its budget it would fault again at
                // once: it starts when its period is over.
                tasks[target].state = if overdrawn(tasks, target) {
                    TaskState::Sleeping(tasks[target].until)
                } else {
                    TaskState::Runnable
                };
                tasks[target].pending = 0;
                Effect::Restart { task: target }
            }
            _ => Effect::Nothing,
        }
    } else {
        fault(tasks, tid)
    }
}

/// Whether task `target` exists and task `tid` is its supervisor.
fn supervises(tasks: &[Task], tid: usize, target: usize) -> bool {
    if target < tasks.len() {
        let policy = tasks[target].on_fault;
        match policy {
            OnFault::Report { to, .. } => to == tid,
            _ => false,
        }
    } else {
        false
    }
}

/// Whether interrupt `line` belongs to task `tid`.
fn owns(interrupts: &[Interrupt], tid: usize, line: u32) -> bool {
    match entry_of(interrupts, line) {
        Some(entry) => entry.owner == tid,
        None => false,
    }
}

/// Whether task `tid` exists and waits for the answer of task `of`.
fn awaits(tasks: &[Task], tid: usize, of: usize) -> bool {
    if tid < tasks.len() {
        let state = tasks[tid].state;
        match state {
            TaskState::Awaiting(to) => to == of,
            _ => false,
        }
    } else {
        false
    }
}

/// Whether no task sleeps until a time before `last`.
fn settled(tasks: &[Task], last: u64) -> bool {
    let mut ok = true;
    let mut i: usize = 0;
    while i < tasks.len() {
        let state = tasks[i].state;
        if let Some(wake_at) = wake_time(state)
            && wake_at < last
        {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// Whether every task that waits for a task has a channel to it.
fn waits_permitted(tasks: &[Task], channels: &[Channel]) -> bool {
    let mut ok = true;
    let mut i: usize = 0;
    while i < tasks.len() {
        let state = tasks[i].state;
        if let Some(to) = partner(state)
            && !permitted(channels, i, to)
        {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// Whether no task that waits for a message has a notification that it has
/// not taken.
fn attentive(tasks: &[Task]) -> bool {
    let mut ok = true;
    let mut i: usize = 0;
    while i < tasks.len() {
        let entry = tasks[i];
        if let TaskState::Receiving(_) = entry.state
            && entry.pending != 0
        {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// Whether the state is as every kernel entry leaves it: `current` is the
/// task that the scheduler selects from `tasks`, no task sleeps until a
/// time before `last`, the time of the last entry, every task that waits
/// for a task has a channel to it, and no task that waits for a message
/// has a notification that it has not taken.
///
/// [`step`] leaves the state so whenever it finds it so. The shell checks
/// it at the next entry: a state that is not so has been changed by
/// something else, such as a fault of the hardware.
///
/// Proven in `proofs/DeRTOS/Proofs/Kernel.lean`.
// IMPLEMENTS: REQ-KRN-003
// IMPLEMENTS: REQ-IPC-004
// IMPLEMENTS: REQ-NTF-003
// IMPLEMENTS: REQ-KRN-001
pub fn consistent(tasks: &[Task], channels: &[Channel], current: Option<usize>, last: u64) -> bool {
    if settled(tasks, last) && waits_permitted(tasks, channels) && attentive(tasks) {
        match pick_next(tasks) {
            Some(next) => match current {
                Some(tid) => tid == next,
                None => false,
            },
            #[expect(
                clippy::redundant_pattern_matching,
                reason = "`Option::is_none` would be one more function of the standard library whose model by Aeneas the proofs rest on"
            )]
            None => match current {
                Some(_) => false,
                None => true,
            },
        }
    } else {
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::Budget;
    use crate::task::store;

    /// Task 1 may send to task 0, and so may task 2.
    const CHANNELS: [Channel; 2] = [Channel { from: 1, to: 0 }, Channel { from: 2, to: 0 }];

    /// Task 0 may set two notifications for task 1, and task 2 a third.
    /// Task 1 may set one for task 0.
    const SIGNALS: [Signal; 4] = [
        Signal {
            from: 1,
            to: 0,
            bits: 0b1000,
        },
        Signal {
            from: 0,
            to: 1,
            bits: 0b011,
        },
        Signal {
            from: 2,
            to: 1,
            bits: 0b100,
        },
        // To the first task that does not exist.
        Signal {
            from: 0,
            to: 3,
            bits: 0b01,
        },
    ];

    /// Line 7 belongs to task 1 and line 9 to task 0. The second entry
    /// for line 7 counts for nothing, and neither does the task that does
    /// not exist or the entry without a notification.
    const INTERRUPTS: [Interrupt; 5] = [
        Interrupt {
            line: 7,
            owner: 1,
            bits: 0b1_0000,
        },
        Interrupt {
            line: 9,
            owner: 0,
            bits: 0b10_0000,
        },
        Interrupt {
            line: 7,
            owner: 2,
            bits: 0b100_0000,
        },
        Interrupt {
            line: 11,
            owner: 3,
            bits: 1,
        },
        Interrupt {
            line: 12,
            owner: 2,
            bits: 0,
        },
    ];

    fn step(tasks: &mut [Task], event: Event, now: u64) -> Decision {
        super::step(
            tasks,
            &CHANNELS,
            &SIGNALS,
            &INTERRUPTS,
            &[],
            event,
            now,
            now,
        )
    }

    fn consistent(tasks: &[Task], current: Option<usize>, last: u64) -> bool {
        super::consistent(tasks, &CHANNELS, current, last)
    }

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

    /// A server, task 0, and two clients; task 2 is the more urgent client.
    fn clients() -> [Task; 3] {
        [
            task(0, TaskState::Runnable),
            task(2, TaskState::Runnable),
            task(1, TaskState::Runnable),
        ]
    }

    fn table() -> [Task; 2] {
        [task(0, TaskState::Runnable), task(1, TaskState::Runnable)]
    }

    // TESTS: REQ-SYS-001
    #[test]
    fn sleep_call_becomes_sleep_event() {
        let event = syscall(1, SYS_SLEEP_UNTIL, 7, 3, 500);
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
        assert!(matches!(syscall(1, 99, 0, 0, 0), Event::Fault { tid: 1 }));
        assert!(matches!(syscall(1, 8, 0, 0, 0), Event::Fault { tid: 1 }));
    }

    // TESTS: REQ-SYS-001
    #[test]
    fn the_call_for_an_interrupt_names_its_line() {
        let enable = syscall(1, SYS_ENABLE, 7, 3, 500);
        assert!(matches!(enable, Event::Enable { tid: 1, line: 3 }));
    }

    // TESTS: REQ-SYS-001
    #[test]
    fn the_calls_for_messages_name_their_partner() {
        let send = syscall(1, SYS_SEND, 7, 3, 500);
        assert!(matches!(send, Event::Send { tid: 1, to: 7 }));
        let receive = syscall(1, SYS_RECEIVE, 7, 3, 500);
        assert!(matches!(
            receive,
            Event::Receive {
                tid: 1,
                until: None
            }
        ));
        let limited = syscall(1, SYS_RECEIVE_UNTIL, 7, 3, 500);
        assert!(matches!(
            limited,
            Event::Receive {
                tid: 1,
                until: Some(500)
            }
        ));
        let reply = syscall(1, SYS_REPLY, 7, 3, 500);
        assert!(matches!(reply, Event::Reply { tid: 1, to: 7 }));
        let notify = syscall(1, SYS_NOTIFY, 7, 3, 500);
        assert!(matches!(
            notify,
            Event::Notify {
                tid: 1,
                to: 7,
                bits: 3
            }
        ));
    }

    // TESTS: REQ-IPC-001
    // TESTS: REQ-IPC-002
    #[test]
    fn a_message_goes_to_a_receiver_that_waits_and_the_answer_comes_back() {
        let mut tasks = table();
        let waits = step(
            &mut tasks,
            Event::Receive {
                tid: 0,
                until: None,
            },
            0,
        );
        assert!(matches!(tasks[0].state, TaskState::Receiving(None)));
        assert_eq!((waits.run, waits.effect), (Some(1), Effect::Nothing));

        let sent = step(&mut tasks, Event::Send { tid: 1, to: 0 }, 0);
        assert!(matches!(tasks[0].state, TaskState::Runnable));
        assert!(matches!(tasks[1].state, TaskState::Awaiting(0)));
        assert_eq!(
            (sent.run, sent.effect),
            (Some(0), Effect::Message { from: 1, to: 0 })
        );

        let answered = step(&mut tasks, Event::Reply { tid: 0, to: 1 }, 0);
        assert!(matches!(tasks[1].state, TaskState::Runnable));
        assert_eq!(
            (answered.run, answered.effect),
            (Some(0), Effect::Message { from: 0, to: 1 })
        );
    }

    // TESTS: REQ-IPC-001
    #[test]
    fn a_sender_waits_until_its_message_is_taken() {
        let mut tasks = table();
        step(
            &mut tasks,
            Event::Sleep {
                tid: 0,
                wake_at: 100,
            },
            0,
        );
        let sent = step(&mut tasks, Event::Send { tid: 1, to: 0 }, 0);
        assert!(matches!(tasks[1].state, TaskState::Sending(0)));
        assert_eq!((sent.run, sent.effect), (None, Effect::Nothing));
        assert_eq!(sent.wake_at, Some(100));

        step(&mut tasks, Event::Timer, 100);
        let taken = step(
            &mut tasks,
            Event::Receive {
                tid: 0,
                until: None,
            },
            100,
        );
        assert!(matches!(tasks[0].state, TaskState::Runnable));
        assert!(matches!(tasks[1].state, TaskState::Awaiting(0)));
        assert_eq!(
            (taken.run, taken.effect),
            (Some(0), Effect::Message { from: 1, to: 0 })
        );
        // There was one message: the receiver now waits for the next.
        let waits = step(
            &mut tasks,
            Event::Receive {
                tid: 0,
                until: None,
            },
            100,
        );
        assert!(matches!(tasks[0].state, TaskState::Receiving(None)));
        assert_eq!((waits.run, waits.effect), (None, Effect::Nothing));
    }

    // TESTS: REQ-IPC-001
    #[test]
    fn the_message_of_the_most_urgent_sender_is_taken_first() {
        let mut tasks = clients();
        tasks[0].state = TaskState::Sleeping(100);
        step(&mut tasks, Event::Send { tid: 2, to: 0 }, 0);
        step(&mut tasks, Event::Send { tid: 1, to: 0 }, 0);
        step(&mut tasks, Event::Timer, 100);
        let first = step(
            &mut tasks,
            Event::Receive {
                tid: 0,
                until: None,
            },
            100,
        );
        assert_eq!(first.effect, Effect::Message { from: 2, to: 0 });
        let second = step(
            &mut tasks,
            Event::Receive {
                tid: 0,
                until: None,
            },
            100,
        );
        assert_eq!(second.effect, Effect::Message { from: 1, to: 0 });
        // Among equally urgent senders, the first in the table.
        let mut tasks = [
            task(0, TaskState::Runnable),
            task(1, TaskState::Sending(0)),
            task(1, TaskState::Sending(0)),
        ];
        let taken = step(
            &mut tasks,
            Event::Receive {
                tid: 0,
                until: None,
            },
            0,
        );
        assert_eq!(taken.effect, Effect::Message { from: 1, to: 0 });
        // A message to another task is not taken.
        let mut tasks = [
            task(0, TaskState::Runnable),
            task(1, TaskState::Sending(2)),
            task(1, TaskState::Awaiting(0)),
        ];
        let taken = step(
            &mut tasks,
            Event::Receive {
                tid: 0,
                until: None,
            },
            0,
        );
        assert_eq!(taken.effect, Effect::Nothing);
        assert!(matches!(tasks[0].state, TaskState::Receiving(None)));
    }

    // TESTS: REQ-IPC-001
    #[test]
    fn a_task_that_sends_where_it_has_no_channel_is_stopped() {
        // The other way round, to itself, and to a task that does not exist.
        for to in [1, 0, 2, usize::MAX] {
            let mut tasks = table();
            let sent = step(&mut tasks, Event::Send { tid: 0, to }, 0);
            assert!(matches!(tasks[0].state, TaskState::Faulted));
            assert!(matches!(tasks[1].state, TaskState::Runnable));
            assert_eq!((sent.run, sent.effect), (Some(1), Effect::Nothing));
        }
        // A channel to a task that the table does not hold is no channel.
        let mut tasks = [task(1, TaskState::Runnable)];
        let channels = [Channel { from: 0, to: 1 }];
        super::step(
            &mut tasks,
            &channels,
            &[],
            &[],
            &[],
            Event::Send { tid: 0, to: 1 },
            0,
            0,
        );
        assert!(matches!(tasks[0].state, TaskState::Faulted));
    }

    // TESTS: REQ-IPC-002
    #[test]
    fn a_task_that_answers_a_task_that_does_not_wait_for_it_is_stopped() {
        let waiting_for_another = task(1, TaskState::Awaiting(2));
        let not_taken_yet = task(1, TaskState::Sending(0));
        for client in [table()[1], waiting_for_another, not_taken_yet] {
            let mut tasks = [table()[0], client];
            let answered = step(&mut tasks, Event::Reply { tid: 0, to: 1 }, 0);
            assert!(matches!(tasks[0].state, TaskState::Faulted));
            assert_eq!(answered.effect, Effect::Nothing);
        }
        let mut tasks = table();
        step(&mut tasks, Event::Reply { tid: 0, to: 2 }, 0);
        assert!(matches!(tasks[0].state, TaskState::Faulted));
    }

    // TESTS: REQ-IPC-003
    #[test]
    fn a_message_to_a_task_that_has_faulted_fails_at_once() {
        let mut tasks = table();
        step(&mut tasks, Event::Fault { tid: 0 }, 0);
        let sent = step(&mut tasks, Event::Send { tid: 1, to: 0 }, 0);
        assert!(matches!(tasks[1].state, TaskState::Runnable));
        assert_eq!((sent.run, sent.effect), (Some(1), Effect::Nothing));
    }

    // TESTS: REQ-IPC-003
    #[test]
    fn the_fault_of_a_task_lets_those_continue_that_wait_for_it() {
        let mut tasks = [
            task(0, TaskState::Runnable),
            task(1, TaskState::Sending(0)),
            task(2, TaskState::Awaiting(0)),
            task(3, TaskState::Sending(1)),
            task(4, TaskState::Receiving(None)),
        ];
        let faulted = step(&mut tasks, Event::Fault { tid: 0 }, 0);
        assert!(matches!(tasks[0].state, TaskState::Faulted));
        assert!(matches!(tasks[1].state, TaskState::Runnable));
        assert!(matches!(tasks[2].state, TaskState::Runnable));
        assert!(matches!(tasks[3].state, TaskState::Sending(1)));
        assert!(matches!(tasks[4].state, TaskState::Receiving(None)));
        assert_eq!((faulted.run, faulted.effect), (Some(1), Effect::Nothing));
        // So does a fault that the kernel finds in a call.
        let mut tasks = [
            task(0, TaskState::Runnable),
            task(1, TaskState::Awaiting(0)),
        ];
        step(&mut tasks, Event::Reply { tid: 0, to: 0 }, 0);
        assert!(matches!(tasks[1].state, TaskState::Runnable));
    }

    // TESTS: REQ-KRN-002
    #[test]
    fn a_call_in_the_name_of_a_task_that_waits_is_ignored() {
        for event in [
            || Event::Send { tid: 1, to: 0 },
            || Event::Receive {
                tid: 1,
                until: None,
            },
            || Event::Reply { tid: 1, to: 0 },
            || Event::Fault { tid: 1 },
        ] {
            let mut tasks = [task(0, TaskState::Runnable), task(1, TaskState::Sending(0))];
            let decision = step(&mut tasks, event(), 0);
            assert!(matches!(tasks[0].state, TaskState::Runnable));
            assert!(matches!(tasks[1].state, TaskState::Sending(0)));
            assert_eq!((decision.run, decision.effect), (Some(0), Effect::Nothing));
        }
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
        assert_eq!(decision.sleep, None);
    }

    /// A table of a supervisor and a task with a budget of 30 ticks in
    /// every 100, of whose fault the supervisor is told.
    fn budgeted() -> [Task; 2] {
        let limited = Task {
            on_fault: OnFault::Report { to: 0, bits: 1 },
            budget: Some(Budget {
                ticks: 30,
                period: 100,
            }),
            ..task(1, TaskState::Runnable)
        };
        [task(0, TaskState::Sleeping(1000)), limited]
    }

    fn step_since(tasks: &mut [Task], event: Event, last: u64, now: u64) -> Decision {
        super::step(
            tasks,
            &CHANNELS,
            &SIGNALS,
            &INTERRUPTS,
            &[],
            event,
            last,
            now,
        )
    }

    // TESTS: REQ-BUD-001
    // TESTS: REQ-BUD-002
    // TESTS: REQ-BUD-003
    #[test]
    fn a_task_that_still_runs_when_its_budget_is_used_up_has_faulted() {
        let mut tasks = budgeted();
        // The task is selected at 200: the timer is set for the end of its
        // budget, which is before the supervisor wakes.
        let begins = step_since(&mut tasks, Event::Timer, 200, 200);
        assert_eq!((begins.run, begins.wake_at), (Some(1), Some(230)));
        // An interrupt at 210: ten ticks are gone, twenty are left.
        let between = step_since(&mut tasks, Event::Interrupt { line: 99 }, 200, 210);
        assert_eq!((between.run, between.wake_at), (Some(1), Some(230)));
        assert_eq!((tasks[1].left, tasks[1].until), (20, 300));
        // The timer at 230 finds it running with nothing left.
        let ends = step_since(&mut tasks, Event::Timer, 210, 230);
        assert!(matches!(tasks[1].state, TaskState::Faulted));
        assert_eq!((ends.run, ends.wake_at), (None, Some(1000)));
        assert_eq!(tasks[0].pending, 1);
    }

    // TESTS: REQ-BUD-002
    // TESTS: REQ-BUD-003
    #[test]
    fn with_nothing_left_no_call_lets_a_task_run_on_and_only_an_interrupt_is_not_its_fault() {
        let mut tasks = budgeted();
        step_since(&mut tasks, Event::Timer, 200, 200);
        // The interrupt of a device at 230, when nothing is left, is dealt
        // with as what it is, and the timer is set for at once.
        let foreign = step_since(&mut tasks, Event::Interrupt { line: 99 }, 200, 230);
        assert!(matches!(tasks[1].state, TaskState::Runnable));
        assert_eq!((foreign.run, foreign.wake_at), (Some(1), Some(230)));
        // The task calls the kernel before the timer comes, to sleep. That
        // does not help it: it has run on with nothing left.
        let sleeps = Event::Sleep {
            tid: 1,
            wake_at: 500,
        };
        let ends = step_since(&mut tasks, sleeps, 230, 230);
        assert!(matches!(tasks[1].state, TaskState::Faulted));
        assert_eq!((ends.run, tasks[0].pending), (None, 1));
    }

    // TESTS: REQ-BUD-002
    // TESTS: REQ-BUD-003
    #[test]
    fn a_task_that_stops_in_time_keeps_what_is_left_until_its_period_ends() {
        let mut tasks = budgeted();
        step_since(&mut tasks, Event::Timer, 200, 200);
        // It sleeps after 25 ticks, and runs again in the same period:
        // five ticks are left.
        let sleeps = Event::Sleep {
            tid: 1,
            wake_at: 250,
        };
        step_since(&mut tasks, sleeps, 200, 225);
        let again = step_since(&mut tasks, Event::Timer, 225, 250);
        assert_eq!((again.run, again.wake_at), (Some(1), Some(255)));
        // A timer event while something is left stops nobody.
        let early = step_since(&mut tasks, Event::Timer, 250, 252);
        assert!(matches!(tasks[1].state, TaskState::Runnable));
        assert_eq!((early.run, early.wake_at), (Some(1), Some(255)));
        // With three ticks left two ticks before the period ends, the
        // timer is set for the end of the period, and a new one begins.
        let sleeps = Event::Sleep {
            tid: 1,
            wake_at: 298,
        };
        step_since(&mut tasks, sleeps, 252, 252);
        let late = step_since(&mut tasks, Event::Timer, 252, 298);
        assert_eq!((late.run, late.wake_at), (Some(1), Some(300)));
        let renewed = step_since(&mut tasks, Event::Timer, 298, 300);
        assert!(matches!(tasks[1].state, TaskState::Runnable));
        assert_eq!((renewed.run, renewed.wake_at), (Some(1), Some(330)));
        let charged = step_since(&mut tasks, Event::Interrupt { line: 99 }, 300, 310);
        assert_eq!((tasks[1].left, tasks[1].until), (20, 400));
        assert_eq!(charged.wake_at, Some(330));
    }

    // TESTS: REQ-BUD-003
    #[test]
    fn the_timer_is_set_for_a_wake_up_time_that_is_before_the_end_of_the_budget() {
        let mut tasks = budgeted();
        tasks[0].state = TaskState::Sleeping(210);
        let decision = step_since(&mut tasks, Event::Timer, 200, 200);
        assert_eq!((decision.run, decision.wake_at), (Some(1), Some(210)));
    }

    // TESTS: REQ-BUD-004
    #[test]
    fn a_task_restarted_with_nothing_left_starts_when_its_period_is_over() {
        let mut tasks = budgeted();
        step_since(&mut tasks, Event::Timer, 200, 200);
        step_since(&mut tasks, Event::Timer, 200, 230);
        // The supervisor has been told, and restarts the task at once.
        tasks[0].state = TaskState::Runnable;
        let restart = || Event::Restart { tid: 0, task: 1 };
        let restarted = step_since(&mut tasks, restart(), 230, 231);
        assert_eq!(restarted.effect, Effect::Restart { task: 1 });
        assert!(matches!(tasks[1].state, TaskState::Sleeping(300)));
        // A task that faults with something left is runnable at once, and
        // so is one whose period is over when it is restarted.
        let mut tasks = budgeted();
        step_since(&mut tasks, Event::Timer, 200, 200);
        step_since(&mut tasks, Event::Fault { tid: 1 }, 200, 210);
        tasks[0].state = TaskState::Runnable;
        step_since(&mut tasks, restart(), 210, 211);
        assert!(matches!(tasks[1].state, TaskState::Runnable));
        let mut tasks = budgeted();
        step_since(&mut tasks, Event::Timer, 200, 200);
        step_since(&mut tasks, Event::Timer, 200, 230);
        tasks[0].state = TaskState::Runnable;
        let late = step_since(&mut tasks, restart(), 230, 300);
        assert_eq!(late.run, Some(0));
        assert!(matches!(tasks[1].state, TaskState::Runnable));
    }

    // TESTS: REQ-SLP-001
    // TESTS: REQ-SLP-002
    // TESTS: REQ-SLP-003
    #[test]
    fn the_processor_sleeps_while_no_task_runs_and_wakes_in_time() {
        // Waking takes 3 ticks from the first sleep state, 20 from the
        // second.
        let sleeps = [SleepState { wake: 3 }, SleepState { wake: 20 }];
        let step = |tasks: &mut [Task], event, now| {
            super::step(
                tasks,
                &CHANNELS,
                &SIGNALS,
                &INTERRUPTS,
                &sleeps,
                event,
                now,
                now,
            )
        };
        let mut tasks = table();
        // While a task runs the timer is set for the wake-up time itself.
        let sleeps_until = |tid| Event::Sleep { tid, wake_at: 100 };
        let runs = step(&mut tasks, sleeps_until(0), 10);
        assert_eq!(
            (runs.run, runs.wake_at, runs.sleep),
            (Some(1), Some(100), Some(0))
        );
        // Task 1 has line 7 and allows the first sleep state while it
        // waits for a message. The timer is set earlier by the 3 ticks.
        tasks[1].depth = 1;
        let waits = step(
            &mut tasks,
            Event::Receive {
                tid: 1,
                until: None,
            },
            10,
        );
        assert_eq!(
            (waits.run, waits.wake_at, waits.sleep),
            (None, Some(97), Some(1))
        );
        // The timer comes when 3 ticks are left, which is not more than
        // waking takes: now the processor only waits.
        let later = step(&mut tasks, Event::Timer, 97);
        assert_eq!(
            (later.run, later.wake_at, later.sleep),
            (None, Some(100), Some(0))
        );
        // Once task 0 has faulted, only the interrupt can end the wait.
        step(&mut tasks, Event::Timer, 100);
        let alone = step(&mut tasks, Event::Fault { tid: 0 }, 100);
        assert_eq!(
            (alone.run, alone.wake_at, alone.sleep),
            (None, None, Some(1))
        );
        let raised = step(&mut tasks, Event::Interrupt { line: 7 }, 500);
        assert_eq!((raised.run, raised.sleep), (Some(1), Some(0)));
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

    // TESTS: REQ-KRN-003
    #[test]
    fn a_step_leaves_a_consistent_state() {
        let mut tasks = table();
        assert!(!consistent(&tasks, None, 0));
        let first = step(&mut tasks, Event::Timer, 5);
        assert!(consistent(&tasks, first.run, 5));
        let second = step(&mut tasks, syscall(0, SYS_SLEEP_UNTIL, 0, 0, 9), 6);
        assert!(consistent(&tasks, second.run, 6));
        let third = step(&mut tasks, Event::Fault { tid: 1 }, 7);
        assert!(consistent(&tasks, third.run, 7));
        assert!(third.run.is_none());
    }

    // TESTS: REQ-KRN-003
    #[test]
    fn a_state_that_no_step_leaves_is_not_consistent() {
        let sleeping = |wake_at| task(0, TaskState::Sleeping(wake_at));
        let runnable = task(1, TaskState::Runnable);
        // Task 1 runs while task 0 sleeps until 9, last seen at time 6.
        let tasks = [sleeping(9), runnable];
        assert!(consistent(&tasks, Some(1), 6));
        assert!(consistent(&tasks, Some(1), 9));
        // Another task runs, or none, or one that does not exist.
        assert!(!consistent(&tasks, Some(0), 6));
        assert!(!consistent(&tasks, None, 6));
        assert!(!consistent(&tasks, Some(2), 6));
        // A task sleeps until a time that had passed at the last entry.
        assert!(!consistent(&tasks, Some(1), 10));
        assert!(!consistent(&[sleeping(5), runnable], Some(1), 6));
        // Nothing runs although a task could.
        assert!(consistent(&[sleeping(9), sleeping(7)], None, 6));
        assert!(!consistent(&[sleeping(9), sleeping(5)], None, 6));
        assert!(!consistent(&[sleeping(9), sleeping(7)], Some(0), 6));
        assert!(consistent(&[], None, 6));
        assert!(!consistent(&[], Some(0), 6));
    }

    fn notify(tasks: &mut [Task], tid: usize, to: usize, bits: u32) -> Decision {
        step(tasks, Event::Notify { tid, to, bits }, 0)
    }

    // TESTS: REQ-NTF-001
    #[test]
    fn a_notification_goes_at_once_to_a_task_that_waits_for_a_message() {
        let mut tasks = clients();
        step(
            &mut tasks,
            Event::Receive {
                tid: 1,
                until: None,
            },
            0,
        );
        assert!(matches!(tasks[1].state, TaskState::Receiving(None)));

        let notified = notify(&mut tasks, 0, 1, 0b01);
        assert_eq!(notified.effect, Effect::Notification { to: 1, bits: 0b01 });
        assert!(matches!(tasks[1].state, TaskState::Runnable));
        // It has been taken, and the task that notified continues.
        assert_eq!(tasks[1].pending, 0);
        assert_eq!(notified.run, Some(0));
    }

    // TESTS: REQ-NTF-001
    // TESTS: REQ-NTF-002
    #[test]
    fn a_notification_is_kept_until_the_task_asks_for_a_message() {
        let mut tasks = clients();
        assert_eq!(notify(&mut tasks, 0, 1, 0b01).effect, Effect::Nothing);
        assert_eq!(notify(&mut tasks, 2, 1, 0b100).effect, Effect::Nothing);
        // Setting it again changes nothing.
        assert_eq!(notify(&mut tasks, 0, 1, 0b01).effect, Effect::Nothing);
        assert_eq!(tasks[1].pending, 0b101);

        // It gets all of them at once, and does not wait.
        let taken = step(
            &mut tasks,
            Event::Receive {
                tid: 1,
                until: None,
            },
            0,
        );
        let all = Effect::Notification { to: 1, bits: 0b101 };
        assert_eq!(taken.effect, all);
        assert!(matches!(tasks[1].state, TaskState::Runnable));
        assert_eq!(tasks[1].pending, 0);
        // The next time there is nothing, and it waits.
        let waits = step(
            &mut tasks,
            Event::Receive {
                tid: 1,
                until: None,
            },
            0,
        );
        assert_eq!(waits.effect, Effect::Nothing);
        assert!(matches!(tasks[1].state, TaskState::Receiving(None)));
    }

    // TESTS: REQ-NTF-002
    #[test]
    fn notifications_are_taken_before_a_message() {
        let mut tasks = clients();
        step(&mut tasks, Event::Send { tid: 2, to: 0 }, 0);
        notify(&mut tasks, 1, 0, 0b1000);

        let first = step(
            &mut tasks,
            Event::Receive {
                tid: 0,
                until: None,
            },
            0,
        );
        let notification = Effect::Notification {
            to: 0,
            bits: 0b1000,
        };
        assert_eq!(first.effect, notification);
        // The message still waits.
        assert!(matches!(tasks[2].state, TaskState::Sending(0)));
        let second = step(
            &mut tasks,
            Event::Receive {
                tid: 0,
                until: None,
            },
            0,
        );
        assert_eq!(second.effect, Effect::Message { from: 2, to: 0 });
    }

    // TESTS: REQ-NTF-001
    #[test]
    fn a_task_that_notifies_as_no_signal_lets_it_is_stopped() {
        // Another task than a signal names, a notification that the signal
        // does not include, none at all, and a task that does not exist:
        // with a signal that names it, and without.
        for (to, bits) in [
            (2, 0b01),
            (1, 0b100),
            (1, 0b111),
            (1, 0),
            (3, 0b01),
            (9, 0b01),
        ] {
            let mut tasks = clients();
            let refused = notify(&mut tasks, 0, to, bits);
            assert_eq!((refused.run, refused.effect), (Some(2), Effect::Nothing));
            assert!(matches!(tasks[0].state, TaskState::Faulted));
            assert!(tasks.iter().all(|task| task.pending == 0));
        }
    }

    // TESTS: REQ-NTF-001
    #[test]
    fn a_notification_wakes_no_task_that_waits_for_something_else() {
        let mut tasks = clients();
        step(
            &mut tasks,
            Event::Sleep {
                tid: 1,
                wake_at: 100,
            },
            0,
        );
        let notified = notify(&mut tasks, 0, 1, 0b10);
        assert_eq!(notified.effect, Effect::Nothing);
        assert!(matches!(tasks[1].state, TaskState::Sleeping(100)));
        assert_eq!(tasks[1].pending, 0b10);
    }

    // TESTS: REQ-NTF-001
    // TESTS: REQ-FLT-001
    #[test]
    fn a_notification_for_a_task_that_has_faulted_is_dropped() {
        let mut tasks = clients();
        step(&mut tasks, Event::Fault { tid: 1 }, 0);
        let notified = notify(&mut tasks, 0, 1, 0b10);
        assert_eq!((notified.run, notified.effect), (Some(0), Effect::Nothing));
        assert!(matches!(tasks[1].state, TaskState::Faulted));
        assert_eq!(tasks[1].pending, 0);
    }

    // TESTS: REQ-KRN-003
    // TESTS: REQ-NTF-003
    #[test]
    fn a_task_that_waits_although_it_has_a_notification_is_not_consistent() {
        let with = |state, pending| {
            let other = Task {
                pending,
                ..task(1, state)
            };
            consistent(&[task(0, TaskState::Runnable), other], Some(0), 0)
        };
        assert!(with(TaskState::Receiving(None), 0));
        assert!(!with(TaskState::Receiving(None), 1));
        assert!(!with(TaskState::Receiving(None), 1 << 31));
        // Any other task may have one.
        assert!(with(TaskState::Sleeping(5), 1));
        assert!(with(TaskState::Faulted, 1));
    }

    // TESTS: REQ-IRQ-001
    #[test]
    fn an_interrupt_notifies_the_task_that_it_belongs_to() {
        // At once, if the task waits for a message: whatever runs, or
        // nothing.
        let mut tasks = clients();
        step(
            &mut tasks,
            Event::Receive {
                tid: 1,
                until: None,
            },
            0,
        );
        let raised = step(&mut tasks, Event::Interrupt { line: 7 }, 0);
        let notification = || Effect::Notification {
            to: 1,
            bits: 0b1_0000,
        };
        assert_eq!((raised.run, raised.effect), (Some(0), notification()));
        assert!(matches!(tasks[1].state, TaskState::Runnable));

        let mut tasks = table();
        step(
            &mut tasks,
            Event::Receive {
                tid: 0,
                until: None,
            },
            0,
        );
        step(
            &mut tasks,
            Event::Receive {
                tid: 1,
                until: None,
            },
            0,
        );
        let raised = step(&mut tasks, Event::Interrupt { line: 7 }, 0);
        assert_eq!((raised.run, raised.effect), (Some(1), notification()));

        // Otherwise it is kept, with what is kept already.
        let mut tasks = clients();
        notify(&mut tasks, 0, 1, 0b01);
        let raised = step(&mut tasks, Event::Interrupt { line: 7 }, 0);
        assert_eq!((raised.run, raised.effect), (Some(0), Effect::Nothing));
        assert_eq!(tasks[1].pending, 0b1_0001);
        assert!(
            tasks
                .iter()
                .all(|task| matches!(task.state, TaskState::Runnable))
        );
    }

    // TESTS: REQ-IRQ-001
    #[test]
    fn an_interrupt_that_belongs_to_no_task_changes_nothing() {
        // A line that the table does not have, one of a task that does not
        // exist, one without a notification, and one of a task that has
        // faulted.
        for line in [8, 11, 12, 9] {
            let mut tasks = clients();
            step(&mut tasks, Event::Fault { tid: 0 }, 0);
            step(
                &mut tasks,
                Event::Receive {
                    tid: 2,
                    until: None,
                },
                0,
            );
            let raised = step(&mut tasks, Event::Interrupt { line }, 0);
            assert_eq!((raised.run, raised.effect), (Some(1), Effect::Nothing));
            assert!(matches!(tasks[0].state, TaskState::Faulted));
            assert!(matches!(tasks[1].state, TaskState::Runnable));
            assert!(matches!(tasks[2].state, TaskState::Receiving(None)));
            assert!(tasks.iter().all(|task| task.pending == 0));
        }
    }

    // TESTS: REQ-IRQ-002
    #[test]
    fn a_task_lets_an_interrupt_of_its_own_through_again() {
        let mut tasks = clients();
        let enabled = step(&mut tasks, Event::Enable { tid: 1, line: 7 }, 0);
        assert_eq!(
            (enabled.run, enabled.effect),
            (Some(0), Effect::Enable { line: 7 })
        );
        assert!(
            tasks
                .iter()
                .all(|task| matches!(task.state, TaskState::Runnable))
        );
        // A task that does not run asks for nothing.
        step(
            &mut tasks,
            Event::Receive {
                tid: 0,
                until: None,
            },
            0,
        );
        let ignored = step(&mut tasks, Event::Enable { tid: 0, line: 9 }, 0);
        assert_eq!(ignored.effect, Effect::Nothing);
        assert!(matches!(tasks[0].state, TaskState::Receiving(None)));
    }

    // TESTS: REQ-IRQ-002
    #[test]
    fn a_task_that_asks_for_an_interrupt_of_another_is_stopped() {
        // The line of another task, a line of which only a later entry
        // names the task, and a line that the table does not have.
        for (tid, line) in [(0, 7), (2, 7), (1, 8)] {
            let mut tasks = clients();
            let refused = step(&mut tasks, Event::Enable { tid, line }, 0);
            assert_eq!(refused.effect, Effect::Nothing);
            assert!(matches!(tasks[tid].state, TaskState::Faulted));
        }
    }

    // TESTS: REQ-SYS-001
    #[test]
    fn the_call_to_restart_names_the_task() {
        let restart = syscall(1, SYS_RESTART, 2, 3, 500);
        assert!(matches!(restart, Event::Restart { tid: 1, task: 2 }));
    }

    /// Three tasks, of which task 0 is the supervisor of task 1. The fault
    /// of task 0 means the safe state, and that of task 2 nothing.
    fn supervised() -> [Task; 3] {
        let report = OnFault::Report { to: 0, bits: 0b100 };
        [
            Task {
                on_fault: OnFault::Halt,
                depth: 0,
                budget: None,
                left: 0,
                until: 0,
                ..task(0, TaskState::Runnable)
            },
            Task {
                on_fault: report,
                depth: 0,
                budget: None,
                left: 0,
                until: 0,
                ..task(1, TaskState::Runnable)
            },
            task(2, TaskState::Runnable),
        ]
    }

    // TESTS: REQ-SUP-001
    #[test]
    fn a_fault_notifies_the_supervisor_of_the_task() {
        // At once, if the supervisor waits for a message.
        let mut tasks = supervised();
        step(
            &mut tasks,
            Event::Receive {
                tid: 0,
                until: None,
            },
            0,
        );
        let faulted = step(&mut tasks, Event::Fault { tid: 1 }, 0);
        let notification = Effect::Notification { to: 0, bits: 0b100 };
        assert_eq!((faulted.run, faulted.effect), (Some(0), notification));
        assert!(matches!(tasks[0].state, TaskState::Runnable));
        assert!(matches!(tasks[1].state, TaskState::Faulted));

        // Otherwise it is kept: whatever stops the task.
        let stops = [
            Event::Fault { tid: 1 },
            Event::Send { tid: 1, to: 2 },
            Event::Reply { tid: 1, to: 0 },
            Event::Notify {
                tid: 1,
                to: 0,
                bits: 0b10,
            },
            Event::Enable { tid: 1, line: 9 },
            Event::Restart { tid: 1, task: 2 },
        ];
        for event in stops {
            let mut tasks = supervised();
            let faulted = step(&mut tasks, event, 0);
            assert_eq!((faulted.run, faulted.effect), (Some(0), Effect::Nothing));
            assert!(matches!(tasks[1].state, TaskState::Faulted));
            assert_eq!(tasks[0].pending, 0b100);
            assert_eq!(tasks[2].pending, 0);
        }

        // A supervisor that waited for the task continues, and finds the
        // notification when it asks for a message.
        let mut tasks = supervised();
        tasks[0].state = TaskState::Sending(1);
        let faulted = step(&mut tasks, Event::Fault { tid: 1 }, 0);
        assert_eq!((faulted.run, faulted.effect), (Some(0), Effect::Nothing));
        assert!(matches!(tasks[0].state, TaskState::Runnable));
        assert_eq!(tasks[0].pending, 0b100);
    }

    // TESTS: REQ-SUP-001
    #[test]
    fn a_fault_that_has_nobody_to_tell_tells_nobody() {
        // No supervisor, a supervisor that has faulted, one that does not
        // exist, and no notification.
        let policies = [
            OnFault::Stop,
            OnFault::Report { to: 2, bits: 1 },
            OnFault::Report { to: 3, bits: 1 },
            OnFault::Report { to: 0, bits: 0 },
        ];
        for on_fault in policies {
            let mut tasks = supervised();
            tasks[1].on_fault = on_fault;
            step(&mut tasks, Event::Fault { tid: 2 }, 0);
            let faulted = step(&mut tasks, Event::Fault { tid: 1 }, 0);
            assert_eq!((faulted.run, faulted.effect), (Some(0), Effect::Nothing));
            assert!(tasks.iter().all(|task| task.pending == 0));
            assert!(matches!(tasks[0].state, TaskState::Runnable));
        }
    }

    // TESTS: REQ-SUP-001
    #[test]
    fn a_fault_that_means_the_safe_state_halts_the_system() {
        // Whatever stops the task.
        for event in [
            Event::Fault { tid: 0 },
            Event::Send { tid: 0, to: 1 },
            Event::Restart { tid: 0, task: 2 },
        ] {
            let mut tasks = supervised();
            let halted = step(&mut tasks, event, 0);
            assert_eq!(halted.effect, Effect::Halt);
            assert!(matches!(tasks[0].state, TaskState::Faulted));
        }
        // A fault in the name of a task that does not run is none.
        let mut tasks = supervised();
        step(
            &mut tasks,
            Event::Receive {
                tid: 0,
                until: None,
            },
            0,
        );
        let ignored = step(&mut tasks, Event::Fault { tid: 0 }, 0);
        assert_eq!(ignored.effect, Effect::Nothing);
    }

    // TESTS: REQ-SUP-002
    // TESTS: REQ-FLT-001
    #[test]
    fn a_supervisor_restarts_a_task_that_has_faulted() {
        let mut tasks = supervised();
        step(&mut tasks, Event::Sleep { tid: 0, wake_at: 5 }, 0);
        // What is kept for a task when it faults does not outlive it.
        tasks[1].pending = 0b1;
        step(&mut tasks, Event::Fault { tid: 1 }, 0);
        // Nothing but the restart lets it run again.
        let later = step(&mut tasks, Event::Timer, 5);
        assert_eq!(later.run, Some(0));
        assert!(matches!(tasks[1].state, TaskState::Faulted));

        let restarted = step(&mut tasks, Event::Restart { tid: 0, task: 1 }, 6);
        assert_eq!(
            (restarted.run, restarted.effect),
            (Some(0), Effect::Restart { task: 1 })
        );
        assert!(matches!(tasks[1].state, TaskState::Runnable));
        assert_eq!(tasks[1].pending, 0);
        // The notification of the fault is still the supervisor's.
        assert_eq!(tasks[0].pending, 0b100);

        // A task that has not faulted is left alone, whatever it does.
        for state in [
            TaskState::Runnable,
            TaskState::Sleeping(9),
            TaskState::Receiving(None),
            TaskState::Sending(0),
            TaskState::Awaiting(0),
        ] {
            let mut tasks = supervised();
            tasks[1].state = state;
            let ignored = step(&mut tasks, Event::Restart { tid: 0, task: 1 }, 0);
            assert_eq!(ignored.effect, Effect::Nothing);
            assert!(matches!(tasks[0].state, TaskState::Runnable));
            let (kept, was) = (store(tasks[1].state), store(state));
            assert_eq!(
                (kept.kind, kept.time, kept.partner),
                (was.kind, was.time, was.partner)
            );
        }
    }

    // TESTS: REQ-SUP-002
    #[test]
    fn a_task_that_restarts_a_task_of_another_is_stopped() {
        // A task that is not the supervisor, a task without a supervisor,
        // the supervisor itself, and a task that does not exist.
        for (tid, task) in [(2, 1), (0, 2), (1, 0), (0, 3), (0, usize::MAX)] {
            let mut tasks = supervised();
            step(&mut tasks, Event::Fault { tid: 2 }, 0);
            tasks[2].state = if tid == 2 {
                TaskState::Runnable
            } else {
                TaskState::Faulted
            };
            tasks[1].state = if tid == 1 {
                TaskState::Runnable
            } else {
                TaskState::Faulted
            };
            let refused = step(&mut tasks, Event::Restart { tid, task }, 0);
            assert!(!matches!(refused.effect, Effect::Restart { .. }));
            assert!(matches!(tasks[tid].state, TaskState::Faulted));
            // Nothing that had faulted runs again.
            assert!(tid == 1 || matches!(tasks[1].state, TaskState::Faulted));
            assert!(tid == 2 || matches!(tasks[2].state, TaskState::Faulted));
        }
    }

    // TESTS: REQ-KRN-003
    #[test]
    fn faults_and_restarts_leave_a_consistent_state() {
        let mut tasks = supervised();
        let events = [
            Event::Receive {
                tid: 0,
                until: None,
            },
            Event::Fault { tid: 1 },
            Event::Restart { tid: 0, task: 1 },
            Event::Receive {
                tid: 0,
                until: None,
            },
            Event::Restart { tid: 2, task: 1 },
            Event::Send { tid: 1, to: 2 },
            Event::Restart { tid: 0, task: 1 },
            Event::Fault { tid: 0 },
        ];
        for (now, event) in (0..).zip(events) {
            let decision = step(&mut tasks, event, now);
            assert!(consistent(&tasks, decision.run, now));
        }
    }

    // TESTS: REQ-KRN-003
    // TESTS: REQ-NTF-003
    #[test]
    fn interrupts_leave_a_consistent_state() {
        let mut tasks = clients();
        let events = [
            Event::Interrupt { line: 7 },
            Event::Receive {
                tid: 1,
                until: None,
            },
            Event::Receive {
                tid: 1,
                until: None,
            },
            Event::Interrupt { line: 7 },
            Event::Enable { tid: 1, line: 7 },
            Event::Receive {
                tid: 0,
                until: None,
            },
            Event::Interrupt { line: 9 },
            Event::Enable { tid: 0, line: 7 },
            Event::Interrupt { line: 9 },
        ];
        for (now, event) in (0..).zip(events) {
            let decision = step(&mut tasks, event, now);
            assert!(consistent(&tasks, decision.run, now));
        }
    }

    // TESTS: REQ-KRN-003
    // TESTS: REQ-NTF-003
    #[test]
    fn notifications_leave_a_consistent_state() {
        let mut tasks = clients();
        let events = [
            Event::Notify {
                tid: 0,
                to: 1,
                bits: 0b01,
            },
            Event::Receive {
                tid: 1,
                until: None,
            },
            Event::Receive {
                tid: 1,
                until: None,
            },
            Event::Notify {
                tid: 0,
                to: 1,
                bits: 0b10,
            },
            Event::Receive {
                tid: 0,
                until: None,
            },
            Event::Notify {
                tid: 1,
                to: 0,
                bits: 0b1000,
            },
            Event::Notify {
                tid: 2,
                to: 0,
                bits: 0b1000,
            },
        ];
        for (now, event) in (0..).zip(events) {
            let decision = step(&mut tasks, event, now);
            assert!(consistent(&tasks, decision.run, now));
        }
        // The last of them stopped the task that had no signal for it.
        assert!(matches!(tasks[2].state, TaskState::Faulted));
    }

    // TESTS: REQ-KRN-003
    // TESTS: REQ-IPC-004
    #[test]
    fn a_task_that_waits_where_it_has_no_channel_is_not_consistent() {
        let server = task(0, TaskState::Runnable);
        let waits = |state| consistent(&[server, task(1, state)], Some(0), 0);
        assert!(waits(TaskState::Sending(0)));
        assert!(waits(TaskState::Awaiting(0)));
        assert!(waits(TaskState::Receiving(None)));
        assert!(!waits(TaskState::Sending(1)));
        assert!(!waits(TaskState::Awaiting(2)));
        // The channel leads from the task that waits, not to it.
        let client = task(1, TaskState::Runnable);
        assert!(!consistent(
            &[task(0, TaskState::Sending(1)), client],
            Some(1),
            0
        ));
    }

    // TESTS: REQ-KRN-003
    // TESTS: REQ-IPC-004
    #[test]
    fn messages_leave_a_consistent_state() {
        let mut tasks = clients();
        let events = [
            Event::Receive {
                tid: 0,
                until: None,
            },
            Event::Send { tid: 2, to: 0 },
            Event::Send { tid: 1, to: 0 },
            Event::Reply { tid: 0, to: 2 },
            Event::Receive {
                tid: 0,
                until: None,
            },
            Event::Send { tid: 2, to: 1 },
            Event::Fault { tid: 0 },
        ];
        for (now, event) in (1..).zip(events) {
            let decision = step(&mut tasks, event, now);
            assert!(consistent(&tasks, decision.run, now));
        }
    }

    /// Task 0 asks at time `now` for a message until the time `until`.
    fn receive_until(tasks: &mut [Task], until: u64, now: u64) -> Decision {
        let event = Event::Receive {
            tid: 0,
            until: Some(until),
        };
        step(tasks, event, now)
    }

    // TESTS: REQ-IPC-006
    #[test]
    fn a_task_that_waits_for_a_message_until_a_time_runs_again_at_that_time() {
        let mut tasks = [task(0, TaskState::Runnable)];
        let waits = receive_until(&mut tasks, 50, 10);
        assert!(matches!(tasks[0].state, TaskState::Receiving(Some(50))));
        assert_eq!((waits.run, waits.wake_at), (None, Some(50)));
        assert!(consistent(&tasks, None, 10));

        // Not before its time, whatever enters the kernel.
        let early = step(&mut tasks, Event::Timer, 49);
        assert!(matches!(tasks[0].state, TaskState::Receiving(Some(50))));
        assert_eq!((early.run, early.wake_at), (None, Some(50)));

        let ends = step(&mut tasks, Event::Timer, 50);
        assert!(matches!(tasks[0].state, TaskState::Runnable));
        assert_eq!(
            (ends.run, ends.wake_at, ends.effect),
            (Some(0), None, Effect::Nothing)
        );
    }

    // TESTS: REQ-IPC-006
    #[test]
    fn a_wait_until_a_time_that_has_come_does_not_wait() {
        for until in [0, 9, 10] {
            let mut tasks = [task(0, TaskState::Runnable)];
            let returns = receive_until(&mut tasks, until, 10);
            assert!(matches!(tasks[0].state, TaskState::Runnable));
            assert_eq!((returns.run, returns.effect), (Some(0), Effect::Nothing));
            assert!(consistent(&tasks, Some(0), 10));
        }
    }

    // TESTS: REQ-IPC-006
    #[test]
    fn a_message_ends_a_wait_before_its_time() {
        let mut tasks = clients();
        receive_until(&mut tasks, 50, 10);
        let sent = step(&mut tasks, Event::Send { tid: 1, to: 0 }, 20);
        assert!(matches!(tasks[0].state, TaskState::Runnable));
        assert!(matches!(tasks[1].state, TaskState::Awaiting(0)));
        assert_eq!(
            (sent.run, sent.wake_at, sent.effect),
            (Some(0), None, Effect::Message { from: 1, to: 0 })
        );
        // The time then means nothing any more.
        let later = step(&mut tasks, Event::Timer, 50);
        assert_eq!((later.run, later.effect), (Some(0), Effect::Nothing));
    }

    // TESTS: REQ-IPC-006
    #[test]
    fn a_message_that_waits_is_taken_whatever_the_time_limit() {
        let mut tasks = clients();
        step(&mut tasks, Event::Send { tid: 2, to: 0 }, 10);
        // Even with a time that has passed.
        let taken = receive_until(&mut tasks, 5, 10);
        assert!(matches!(tasks[0].state, TaskState::Runnable));
        assert!(matches!(tasks[2].state, TaskState::Awaiting(0)));
        assert_eq!(taken.effect, Effect::Message { from: 2, to: 0 });
    }

    // TESTS: REQ-IPC-006
    // TESTS: REQ-NTF-001
    // TESTS: REQ-NTF-002
    #[test]
    fn notifications_end_a_wait_before_its_time_and_are_taken_first() {
        let mut tasks = clients();
        receive_until(&mut tasks, 50, 10);
        let notified = notify(&mut tasks, 1, 0, 0b1000);
        assert!(matches!(tasks[0].state, TaskState::Runnable));
        assert_eq!(
            (notified.run, notified.wake_at, notified.effect),
            (
                Some(0),
                None,
                Effect::Notification {
                    to: 0,
                    bits: 0b1000
                }
            )
        );

        // One that is kept is handed over at once.
        let mut tasks = clients();
        tasks[0].pending = 0b1000;
        let taken = receive_until(&mut tasks, 50, 10);
        assert!(matches!(tasks[0].state, TaskState::Runnable));
        assert_eq!(tasks[0].pending, 0);
        assert_eq!(
            taken.effect,
            Effect::Notification {
                to: 0,
                bits: 0b1000
            }
        );
    }

    // TESTS: REQ-IPC-006
    // TESTS: REQ-KRN-003
    // TESTS: REQ-NTF-003
    #[test]
    fn a_wait_whose_time_had_passed_or_with_a_notification_is_not_consistent() {
        let waiting = |until| task(0, TaskState::Receiving(Some(until)));
        assert!(consistent(&[waiting(6)], None, 6));
        assert!(!consistent(&[waiting(5)], None, 6));
        let mut kept = waiting(9);
        kept.pending = 1;
        assert!(!consistent(&[kept], None, 6));
    }
}
