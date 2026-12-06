//! The kernel as a state machine: an event goes in, a decision comes out.
//!
//! Every entry into the kernel, whether a system call, a fault or the timer,
//! is one call to [`step`]. The shell then does what the returned
//! [`Decision`] says and nothing else.

use crate::config::Channel;
use crate::sched::{most_urgent, pick_next};
use crate::task::{Task, TaskState};
use crate::timer::{next_deadline, wake_expired};

/// System call number: sleep until the time given as argument.
pub const SYS_SLEEP_UNTIL: u32 = 0;
/// System call number: send a message to a task and wait for its answer.
pub const SYS_SEND: u32 = 1;
/// System call number: wait for a message.
pub const SYS_RECEIVE: u32 = 2;
/// System call number: answer a message.
pub const SYS_REPLY: u32 = 3;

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
    /// A task waits for a message.
    Receive {
        /// The task that waits.
        tid: usize,
    },
    /// A task answers the message of task `to`.
    Reply {
        /// The task that answers.
        tid: usize,
        /// The task that waits for the answer.
        to: usize,
    },
    /// A task faulted or made an invalid request.
    Fault {
        /// The task at fault.
        tid: usize,
    },
    /// The timer fired.
    Timer,
}

/// What the shell must do after an event.
pub struct Decision {
    /// The task to run, or `None` to idle.
    pub run: Option<usize>,
    /// The time by which the kernel must be entered again with
    /// [`Event::Timer`], or `None` if no task is waiting for time to pass.
    pub wake_at: Option<u64>,
    /// A message to hand over before anything runs: from the first task to
    /// the second.
    pub deliver: Option<(usize, usize)>,
}

/// Turns a system call made by task `tid` into an event. `partner` is the
/// task that the call names, `time` the time that it names.
///
/// An unknown system call number is a fault of the calling task.
///
/// Proven in `proofs/DeRTOS/Proofs/Kernel.lean`.
// IMPLEMENTS: REQ-SYS-001
// IMPLEMENTS: REQ-KRN-001
pub fn syscall(tid: usize, number: u32, partner: usize, time: u64) -> Event {
    if number == SYS_SLEEP_UNTIL {
        Event::Sleep { tid, wake_at: time }
    } else if number == SYS_SEND {
        Event::Send { tid, to: partner }
    } else if number == SYS_RECEIVE {
        Event::Receive { tid }
    } else if number == SYS_REPLY {
        Event::Reply { tid, to: partner }
    } else {
        Event::Fault { tid }
    }
}

/// Handles one event at kernel time `now`.
///
/// Applies the event to the task table, wakes every sleeper whose time has
/// come, and decides which task runs next, when the timer must fire, and
/// which message is handed over. `channels` says who may send to whom.
///
/// Only a runnable task can cause an event, so an event in the name of a
/// task that waits, has faulted or is outside the table is ignored. This is
/// what keeps a faulted task from ever running again.
///
/// Proven in `proofs/DeRTOS/Proofs/Kernel.lean`.
// IMPLEMENTS: REQ-KRN-002
// IMPLEMENTS: REQ-FLT-001
// IMPLEMENTS: REQ-IPC-001
// IMPLEMENTS: REQ-IPC-002
// IMPLEMENTS: REQ-IPC-003
// IMPLEMENTS: REQ-KRN-001
pub fn step(tasks: &mut [Task], channels: &[Channel], event: Event, now: u64) -> Decision {
    let deliver = apply(tasks, channels, event);
    wake_expired(tasks, now);
    Decision {
        run: pick_next(tasks),
        wake_at: next_deadline(tasks),
        deliver,
    }
}

/// Applies an event to the task table. Returns the message to hand over, if
/// the event leads to one.
fn apply(tasks: &mut [Task], channels: &[Channel], event: Event) -> Option<(usize, usize)> {
    match event {
        Event::Sleep { tid, wake_at } => {
            if runnable(tasks, tid) {
                tasks[tid].state = TaskState::Sleeping(wake_at);
            }
            None
        }
        Event::Send { tid, to } => {
            if runnable(tasks, tid) {
                send(tasks, channels, tid, to)
            } else {
                None
            }
        }
        Event::Receive { tid } => {
            if runnable(tasks, tid) {
                receive(tasks, tid)
            } else {
                None
            }
        }
        Event::Reply { tid, to } => {
            if runnable(tasks, tid) {
                reply(tasks, tid, to)
            } else {
                None
            }
        }
        Event::Fault { tid } => {
            if runnable(tasks, tid) {
                fault(tasks, tid);
            }
            None
        }
        Event::Timer => None,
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

/// The task that a task in `state` waits for, if it waits for one.
fn partner(state: TaskState) -> Option<usize> {
    match state {
        TaskState::Sending(to) => Some(to),
        TaskState::Awaiting(to) => Some(to),
        _ => None,
    }
}

/// Stops the runnable task `tid`. Every task that waits for it continues;
/// the message of such a task has failed.
fn fault(tasks: &mut [Task], tid: usize) {
    tasks[tid].state = TaskState::Faulted;
    release(tasks, tid);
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
fn send(tasks: &mut [Task], channels: &[Channel], tid: usize, to: usize) -> Option<(usize, usize)> {
    if to < tasks.len() && permitted(channels, tid, to) {
        let state = tasks[to].state;
        match state {
            TaskState::Receiving => {
                tasks[to].state = TaskState::Runnable;
                tasks[tid].state = TaskState::Awaiting(to);
                Some((tid, to))
            }
            TaskState::Faulted => None,
            _ => {
                tasks[tid].state = TaskState::Sending(to);
                None
            }
        }
    } else {
        fault(tasks, tid);
        None
    }
}

/// The runnable task `tid` asks for a message. It gets the one of the most
/// urgent task that has sent it one, and waits if there is none.
fn receive(tasks: &mut [Task], tid: usize) -> Option<(usize, usize)> {
    match most_urgent(tasks, Some(tid)) {
        Some(from) => {
            tasks[from].state = TaskState::Awaiting(tid);
            Some((from, tid))
        }
        None => {
            tasks[tid].state = TaskState::Receiving;
            None
        }
    }
}

/// The runnable task `tid` answers task `to`, which continues. A task that
/// answers a task that does not wait for its answer is stopped.
fn reply(tasks: &mut [Task], tid: usize, to: usize) -> Option<(usize, usize)> {
    if awaits(tasks, to, tid) {
        tasks[to].state = TaskState::Runnable;
        Some((tid, to))
    } else {
        fault(tasks, tid);
        None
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
        if let TaskState::Sleeping(wake_at) = state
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

/// Whether the kernel can have left its state like this: `current` is the
/// task that the scheduler selects from `tasks`, no task sleeps until a
/// time before `last`, the time of the last entry, and every task that
/// waits for a task has a channel to it.
///
/// [`step`] leaves the state so whenever it finds it so. The shell checks
/// it at the next entry: a state that is not so has been changed by
/// something else, such as a fault of the hardware.
///
/// Proven in `proofs/DeRTOS/Proofs/Kernel.lean`.
// IMPLEMENTS: REQ-KRN-003
// IMPLEMENTS: REQ-IPC-004
// IMPLEMENTS: REQ-KRN-001
pub fn consistent(tasks: &[Task], channels: &[Channel], current: Option<usize>, last: u64) -> bool {
    if settled(tasks, last) && waits_permitted(tasks, channels) {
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

    /// Task 1 may send to task 0, and so may task 2.
    const CHANNELS: [Channel; 2] = [Channel { from: 1, to: 0 }, Channel { from: 2, to: 0 }];

    fn step(tasks: &mut [Task], event: Event, now: u64) -> Decision {
        super::step(tasks, &CHANNELS, event, now)
    }

    fn consistent(tasks: &[Task], current: Option<usize>, last: u64) -> bool {
        super::consistent(tasks, &CHANNELS, current, last)
    }

    const fn task(priority: u8, state: TaskState) -> Task {
        Task { priority, state }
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
        [
            Task {
                priority: 0,
                state: TaskState::Runnable,
            },
            Task {
                priority: 1,
                state: TaskState::Runnable,
            },
        ]
    }

    // TESTS: REQ-SYS-001
    #[test]
    fn sleep_call_becomes_sleep_event() {
        let event = syscall(1, SYS_SLEEP_UNTIL, 7, 500);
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
        assert!(matches!(syscall(1, 99, 0, 0), Event::Fault { tid: 1 }));
        assert!(matches!(syscall(1, 4, 0, 0), Event::Fault { tid: 1 }));
    }

    // TESTS: REQ-SYS-001
    #[test]
    fn the_calls_for_messages_name_their_partner() {
        let send = syscall(1, SYS_SEND, 7, 500);
        assert!(matches!(send, Event::Send { tid: 1, to: 7 }));
        let receive = syscall(1, SYS_RECEIVE, 7, 500);
        assert!(matches!(receive, Event::Receive { tid: 1 }));
        let reply = syscall(1, SYS_REPLY, 7, 500);
        assert!(matches!(reply, Event::Reply { tid: 1, to: 7 }));
    }

    // TESTS: REQ-IPC-001
    // TESTS: REQ-IPC-002
    #[test]
    fn a_message_goes_to_a_receiver_that_waits_and_the_answer_comes_back() {
        let mut tasks = table();
        let waits = step(&mut tasks, Event::Receive { tid: 0 }, 0);
        assert!(matches!(tasks[0].state, TaskState::Receiving));
        assert_eq!((waits.run, waits.deliver), (Some(1), None));

        let sent = step(&mut tasks, Event::Send { tid: 1, to: 0 }, 0);
        assert!(matches!(tasks[0].state, TaskState::Runnable));
        assert!(matches!(tasks[1].state, TaskState::Awaiting(0)));
        assert_eq!((sent.run, sent.deliver), (Some(0), Some((1, 0))));

        let answered = step(&mut tasks, Event::Reply { tid: 0, to: 1 }, 0);
        assert!(matches!(tasks[1].state, TaskState::Runnable));
        assert_eq!((answered.run, answered.deliver), (Some(0), Some((0, 1))));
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
        assert_eq!((sent.run, sent.deliver), (None, None));
        assert_eq!(sent.wake_at, Some(100));

        step(&mut tasks, Event::Timer, 100);
        let taken = step(&mut tasks, Event::Receive { tid: 0 }, 100);
        assert!(matches!(tasks[0].state, TaskState::Runnable));
        assert!(matches!(tasks[1].state, TaskState::Awaiting(0)));
        assert_eq!((taken.run, taken.deliver), (Some(0), Some((1, 0))));
        // There was one message: the receiver now waits for the next.
        let waits = step(&mut tasks, Event::Receive { tid: 0 }, 100);
        assert!(matches!(tasks[0].state, TaskState::Receiving));
        assert_eq!((waits.run, waits.deliver), (None, None));
    }

    // TESTS: REQ-IPC-001
    #[test]
    fn the_message_of_the_most_urgent_sender_is_taken_first() {
        let mut tasks = clients();
        tasks[0].state = TaskState::Sleeping(100);
        step(&mut tasks, Event::Send { tid: 2, to: 0 }, 0);
        step(&mut tasks, Event::Send { tid: 1, to: 0 }, 0);
        step(&mut tasks, Event::Timer, 100);
        let first = step(&mut tasks, Event::Receive { tid: 0 }, 100);
        assert_eq!(first.deliver, Some((2, 0)));
        let second = step(&mut tasks, Event::Receive { tid: 0 }, 100);
        assert_eq!(second.deliver, Some((1, 0)));
        // Among equally urgent senders, the first in the table.
        let mut tasks = [
            task(0, TaskState::Runnable),
            task(1, TaskState::Sending(0)),
            task(1, TaskState::Sending(0)),
        ];
        let taken = step(&mut tasks, Event::Receive { tid: 0 }, 0);
        assert_eq!(taken.deliver, Some((1, 0)));
        // A message to another task is not taken.
        let mut tasks = [
            task(0, TaskState::Runnable),
            task(1, TaskState::Sending(2)),
            task(1, TaskState::Awaiting(0)),
        ];
        let taken = step(&mut tasks, Event::Receive { tid: 0 }, 0);
        assert_eq!(taken.deliver, None);
        assert!(matches!(tasks[0].state, TaskState::Receiving));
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
            assert_eq!((sent.run, sent.deliver), (Some(1), None));
        }
        // A channel to a task that the table does not hold is no channel.
        let mut tasks = [task(1, TaskState::Runnable)];
        let channels = [Channel { from: 0, to: 1 }];
        super::step(&mut tasks, &channels, Event::Send { tid: 0, to: 1 }, 0);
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
            assert_eq!(answered.deliver, None);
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
        assert_eq!((sent.run, sent.deliver), (Some(1), None));
    }

    // TESTS: REQ-IPC-003
    #[test]
    fn the_fault_of_a_task_lets_those_continue_that_wait_for_it() {
        let mut tasks = [
            task(0, TaskState::Runnable),
            task(1, TaskState::Sending(0)),
            task(2, TaskState::Awaiting(0)),
            task(3, TaskState::Sending(1)),
            task(4, TaskState::Receiving),
        ];
        let faulted = step(&mut tasks, Event::Fault { tid: 0 }, 0);
        assert!(matches!(tasks[0].state, TaskState::Faulted));
        assert!(matches!(tasks[1].state, TaskState::Runnable));
        assert!(matches!(tasks[2].state, TaskState::Runnable));
        assert!(matches!(tasks[3].state, TaskState::Sending(1)));
        assert!(matches!(tasks[4].state, TaskState::Receiving));
        assert_eq!((faulted.run, faulted.deliver), (Some(1), None));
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
            || Event::Receive { tid: 1 },
            || Event::Reply { tid: 1, to: 0 },
            || Event::Fault { tid: 1 },
        ] {
            let mut tasks = [task(0, TaskState::Runnable), task(1, TaskState::Sending(0))];
            let decision = step(&mut tasks, event(), 0);
            assert!(matches!(tasks[0].state, TaskState::Runnable));
            assert!(matches!(tasks[1].state, TaskState::Sending(0)));
            assert_eq!((decision.run, decision.deliver), (Some(0), None));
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
        let second = step(&mut tasks, syscall(0, SYS_SLEEP_UNTIL, 0, 9), 6);
        assert!(consistent(&tasks, second.run, 6));
        let third = step(&mut tasks, Event::Fault { tid: 1 }, 7);
        assert!(consistent(&tasks, third.run, 7));
        assert!(third.run.is_none());
    }

    // TESTS: REQ-KRN-003
    #[test]
    fn a_state_that_no_step_leaves_is_not_consistent() {
        let sleeping = |wake_at| Task {
            priority: 0,
            state: TaskState::Sleeping(wake_at),
        };
        let runnable = Task {
            priority: 1,
            state: TaskState::Runnable,
        };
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

    // TESTS: REQ-KRN-003
    // TESTS: REQ-IPC-004
    #[test]
    fn a_task_that_waits_where_it_has_no_channel_is_not_consistent() {
        let server = task(0, TaskState::Runnable);
        let waits = |state| consistent(&[server, task(1, state)], Some(0), 0);
        assert!(waits(TaskState::Sending(0)));
        assert!(waits(TaskState::Awaiting(0)));
        assert!(waits(TaskState::Receiving));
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
            Event::Receive { tid: 0 },
            Event::Send { tid: 2, to: 0 },
            Event::Send { tid: 1, to: 0 },
            Event::Reply { tid: 0, to: 2 },
            Event::Receive { tid: 0 },
            Event::Send { tid: 2, to: 1 },
            Event::Fault { tid: 0 },
        ];
        for (now, event) in (1..).zip(events) {
            let decision = step(&mut tasks, event, now);
            assert!(consistent(&tasks, decision.run, now));
        }
    }
}
