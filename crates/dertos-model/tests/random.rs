//! The core and the kernel glue against the model, on random inputs.
//!
//! The enumeration in `dertos_model::exhaustive` covers small tables
//! completely; these tests reach larger tables, arbitrary values and long
//! sequences of events.

#![allow(
    clippy::arithmetic_side_effects,
    reason = "Overflow checks are on, so an overflow here fails the test"
)]

use std::cell::Cell;
use std::panic::{AssertUnwindSafe, catch_unwind};

use dertos_core::config::{Access, Channel, Owner, Region, Signal, TaskConfig};
use dertos_core::kernel::{
    self, Event, Handover, SYS_NOTIFY, SYS_RECEIVE, SYS_REPLY, SYS_SEND, SYS_SLEEP_UNTIL,
};
use dertos_core::task::{Task, TaskState};
use dertos_kernel::{Board, Halt, Kernel, NOTIFIED, OK, Registers, Trap};
use dertos_model as model;
use proptest::prelude::*;

const TASKS: usize = 6;

/// A recipe for a task. The core's types can be neither printed nor
/// copied freely (nothing in the kernel needs it), so the tests generate
/// recipes and build the real values from them.
#[derive(Clone, Copy, Debug)]
struct TaskRecipe(u8, StateRecipe, u32);

#[derive(Clone, Copy, Debug)]
enum StateRecipe {
    Runnable,
    Faulted,
    Sleeping(u64),
    Receiving,
    Sending(usize),
    Awaiting(usize),
}

impl TaskRecipe {
    fn task(self) -> Task {
        let state = match self.1 {
            StateRecipe::Runnable => TaskState::Runnable,
            StateRecipe::Faulted => TaskState::Faulted,
            StateRecipe::Sleeping(wake_at) => TaskState::Sleeping(wake_at),
            StateRecipe::Receiving => TaskState::Receiving,
            StateRecipe::Sending(to) => TaskState::Sending(to),
            StateRecipe::Awaiting(to) => TaskState::Awaiting(to),
        };
        Task {
            priority: self.0,
            state,
            pending: self.2,
        }
    }
}

fn any_task() -> impl Strategy<Value = TaskRecipe> {
    let state = prop_oneof![
        Just(StateRecipe::Runnable),
        Just(StateRecipe::Faulted),
        any::<u64>().prop_map(StateRecipe::Sleeping),
        (0..100u64).prop_map(StateRecipe::Sleeping),
        Just(StateRecipe::Receiving),
        (0..TASKS + 1).prop_map(StateRecipe::Sending),
        (0..TASKS + 1).prop_map(StateRecipe::Awaiting),
    ];
    let pending = prop_oneof![Just(0u32), 0..8u32, any::<u32>()];
    (0..4u8, state, pending)
        .prop_map(|(priority, state, pending)| TaskRecipe(priority, state, pending))
}

/// A recipe for an event.
#[derive(Clone, Copy, Debug)]
enum Recipe {
    Timer,
    Fault(usize),
    Sleep(usize, u64),
    Send(usize, usize),
    Receive(usize),
    Reply(usize, usize),
    Notify(usize, usize, u32),
}

impl Recipe {
    fn event(self) -> Event {
        match self {
            Recipe::Timer => Event::Timer,
            Recipe::Fault(tid) => Event::Fault { tid },
            Recipe::Sleep(tid, wake_at) => Event::Sleep { tid, wake_at },
            Recipe::Send(tid, to) => Event::Send { tid, to },
            Recipe::Receive(tid) => Event::Receive { tid },
            Recipe::Reply(tid, to) => Event::Reply { tid, to },
            Recipe::Notify(tid, to, bits) => Event::Notify { tid, to, bits },
        }
    }
}

/// Pairs of tasks to make channels of: tasks that exist, and now and then
/// one that does not.
fn any_pairs() -> impl Strategy<Value = Vec<(usize, usize)>> {
    prop::collection::vec((0..TASKS + 1, 0..TASKS + 1), 0..12)
}

fn channels(pairs: &[(usize, usize)]) -> Vec<Channel> {
    let channel = |&(from, to)| Channel { from, to };
    pairs.iter().map(channel).collect()
}

/// Who may notify whom, and with what: tasks that exist, and now and then
/// one that does not.
fn any_grants() -> impl Strategy<Value = Vec<(usize, usize, u32)>> {
    prop::collection::vec((0..TASKS + 1, 0..TASKS + 1, 0..8u32), 0..12)
}

fn signals(grants: &[(usize, usize, u32)]) -> Vec<Signal> {
    let signal = |&(from, to, bits)| Signal { from, to, bits };
    grants.iter().map(signal).collect()
}

fn any_recipe() -> impl Strategy<Value = Recipe> {
    let tid = prop_oneof![0..TASKS + 2, any::<usize>()];
    let wake_at = prop_oneof![0..200u64, any::<u64>()];
    let to = prop_oneof![0..TASKS + 2, any::<usize>()];
    prop_oneof![
        Just(Recipe::Timer),
        tid.clone().prop_map(Recipe::Fault),
        (tid.clone(), wake_at).prop_map(|(tid, wake_at)| Recipe::Sleep(tid, wake_at)),
        (tid.clone(), to.clone()).prop_map(|(tid, to)| Recipe::Send(tid, to)),
        tid.clone().prop_map(Recipe::Receive),
        (tid.clone(), to.clone()).prop_map(|(tid, to)| Recipe::Reply(tid, to)),
        (tid, to, 0..8u32).prop_map(|(tid, to, bits)| Recipe::Notify(tid, to, bits)),
    ]
}

proptest! {
    // TESTS: REQ-KRN-002
    // TESTS: REQ-SCHED-001
    // TESTS: REQ-SCHED-002
    // TESTS: REQ-TIME-001
    // TESTS: REQ-TIME-002
    // TESTS: REQ-IPC-001
    // TESTS: REQ-IPC-002
    // TESTS: REQ-IPC-003
    // TESTS: REQ-NTF-001
    // TESTS: REQ-NTF-002
    #[test]
    fn core_follows_the_model_through_a_sequence_of_events(
        tasks in prop::collection::vec(any_task(), 0..=TASKS),
        pairs in any_pairs(),
        grants in any_grants(),
        steps in prop::collection::vec((any_recipe(), 0..20u64), 0..40),
    ) {
        let mut core_tasks: Vec<Task> = tasks.iter().map(|recipe| recipe.task()).collect();
        let mut model_tasks = core_tasks.clone();
        let (channels, signals) = (channels(&pairs), signals(&grants));
        let mut now = 0u64;
        for (recipe, pause) in steps {
            now += pause;
            let decided = kernel::step(&mut core_tasks, &channels, &signals, recipe.event(), now);
            let expected = model::step(&mut model_tasks, &channels, &signals, recipe.event(), now);
            prop_assert_eq!(decided.run, expected.run);
            prop_assert_eq!(decided.wake_at, expected.wake_at);
            prop_assert!(model::same_handover(&decided.deliver, &expected.deliver));
            prop_assert!(model::same_tasks(&core_tasks, &model_tasks));
        }
    }

    // TESTS: REQ-SYS-001
    #[test]
    fn syscall_decoding_follows_the_model(
        tid: usize,
        number in 0..7u32,
        partner: usize,
        bits: u32,
        time: u64,
    ) {
        let decoded = kernel::syscall(tid, number, partner, bits, time);
        let expected = model::syscall(tid, number, partner, bits, time);
        prop_assert!(model::same_event(&decoded, &expected));
    }
}

/// The registers of a task in the test below: one number, and the six
/// words that a system call passes.
#[derive(Clone, Copy)]
struct Saved {
    id: usize,
    words: [u32; 6],
}

impl Registers for Saved {
    fn words(&self) -> [u32; 6] {
        self.words
    }
    fn set_words(&mut self, words: [u32; 6]) {
        self.words = words;
    }
}

/// A board whose clock the test sets, and which records the alarm. The
/// kernel holds a reference to it, so the test can look at it meanwhile.
#[derive(Default)]
struct TestBoard {
    now: Cell<u64>,
    alarm: Cell<Option<u64>>,
}

impl Board for &TestBoard {
    fn now(&mut self) -> u64 {
        self.now.get()
    }
    fn set_alarm(&mut self, wake_at: Option<u64>) {
        self.alarm.set(wake_at);
    }
    #[expect(
        clippy::panic,
        reason = "how a halt reaches the test, which catches it"
    )]
    fn halt(&mut self, reason: Halt) -> ! {
        std::panic::panic_any(reason)
    }
}

/// What a running task, or the hardware, does next.
#[derive(Clone, Copy, Debug)]
enum Action {
    /// A system call with these six words.
    Syscall([u32; 6]),
    Timer,
    Fault,
    /// The timer interrupts a task whose stack pointer has left its stack.
    Stray,
}

fn any_action() -> impl Strategy<Value = Action> {
    let number = prop_oneof![
        3 => Just(SYS_SLEEP_UNTIL),
        3 => Just(SYS_SEND),
        3 => Just(SYS_RECEIVE),
        3 => Just(SYS_REPLY),
        3 => Just(SYS_NOTIFY),
        1 => any::<u32>(),
    ];
    let partner = prop_oneof![8 => 0..TASKS as u32 + 1, 1 => any::<u32>()];
    // The first word is also the low half of a time, the second its high;
    // and the first is the notifications to set.
    let message = (
        prop_oneof![0..8u32, 0..200u32],
        prop_oneof![9 => Just(0u32), 1 => any::<u32>()],
        any::<[u32; 2]>(),
    );
    let call = (number, partner, message).prop_map(|(number, partner, (low, high, rest))| {
        Action::Syscall([number, partner, low, high, rest[0], rest[1]])
    });
    prop_oneof![
        9 => call,
        3 => Just(Action::Timer),
        1 => Just(Action::Fault),
        1 => Just(Action::Stray),
    ]
}

proptest! {
    // TESTS: REQ-SHL-001
    // TESTS: REQ-CTX-001
    // TESTS: REQ-CTX-002
    // TESTS: REQ-IPC-005
    // TESTS: REQ-NTF-004
    #[test]
    fn kernel_glue_carries_out_what_the_model_decides(
        priorities in prop::array::uniform::<_, TASKS>(0..3u8),
        pairs in prop::collection::vec((0..TASKS, 0..TASKS), 0..16),
        grants in prop::collection::vec((0..TASKS, 0..TASKS, 0..8u32), 0..16),
        actions in prop::collection::vec((any_action(), 0..20u64), 1..80),
    ) {
        let tasks = priorities.map(|priority| Task {
            priority,
            state: TaskState::Runnable,
            pending: 0,
        });
        // The registers of a task are one number here. It is unique and
        // changes every time the task is interrupted, so a mixed-up or
        // stale one is noticed.
        let mut registers: [usize; TASKS] = std::array::from_fn(|tid| 1000 * (tid + 1));
        // The six words that each task finds when it continues.
        let mut words = [[0u32; 6]; TASKS];
        // Of the pairs of tasks, those that may be channels.
        let permitted: Vec<_> = pairs
            .into_iter()
            .filter(|(from, to)| priorities[*to] < priorities[*from])
            .collect();
        let (channels, signals) = (channels(&permitted), signals(&grants));
        let mut model_tasks = tasks;
        let mut current: Option<usize> = None;

        let board = TestBoard::default();
        // A stack of its own for each task makes the configuration valid.
        let config: [TaskConfig; TASKS] = std::array::from_fn(|tid| TaskConfig {
            priority: priorities[tid],
            criticality: 0,
            stack: tid,
        });
        let regions: [Region; TASKS] = std::array::from_fn(|tid| Region {
            owner: Owner::Task(tid),
            base: 0x100 * (tid as u32 + 1),
            size: 0x100,
            access: Access::ReadWrite,
            shared: false,
        });
        let mut kernel = Kernel::boot(&board, &config, &regions, &channels, &signals, |tid, _| {
            Some(Saved { id: registers[tid], words: words[tid] })
        });
        // A position in the stack of a task, and one in no stack.
        let in_stack = |tid: usize| {
            let base = u64::from(regions[tid].base);
            base..base
        };
        let stray = 0..0;

        // The first entry is the boot: the timer, with no task running.
        let boot = [(Action::Timer, 0)];
        for (action, pause) in boot.into_iter().chain(actions) {
            let now = board.now.get() + pause;
            board.now.set(now);

            let nothing = [0; 6];
            let (trap, call, stack, event) = match (action, current) {
                (Action::Syscall(call), Some(tid)) => {
                    let [number, partner, low, high, ..] = call;
                    let time = u64::from(high) << 32 | u64::from(low);
                    let event = model::syscall(tid, number, partner as usize, low, time);
                    (Trap::Syscall, call, in_stack(tid), event)
                }
                (Action::Fault, Some(tid)) => {
                    (Trap::Fault, nothing, in_stack(tid), Event::Fault { tid })
                }
                (Action::Stray, Some(tid)) => {
                    (Trap::Timer, nothing, stray.clone(), Event::Fault { tid })
                }
                // Nothing but the timer happens while no task runs.
                _ => (Trap::Timer, nothing, current.map_or(stray.clone(), in_stack), Event::Timer),
            };
            let id = current.map_or(0, |tid| {
                registers[tid] -= 8;
                registers[tid]
            });
            let mut context = Saved { id, words: call };
            if let Some(tid) = current {
                words[tid] = call;
            }
            let expected = model::step(&mut model_tasks, &channels, &signals, event, now);
            // What is handed to a task replaces its words; nothing else
            // changes any.
            match expected.deliver {
                Handover::Nothing => {}
                Handover::Message { from, to } => {
                    let [_, _, message @ ..] = words[from];
                    let [first, second, third, fourth] = message;
                    words[to] = [OK, from as u32, first, second, third, fourth];
                }
                Handover::Notification { to, bits } => {
                    words[to] = [NOTIFIED, 0, bits, 0, 0, 0];
                }
            }

            let entered = catch_unwind(AssertUnwindSafe(|| {
                kernel.enter(trap, &mut context, stack)
            }));
            let Ok(resumes) = entered else {
                // The kernel halted: only right when nothing can run again.
                prop_assert!(expected.run.is_none() && expected.wake_at.is_none());
                break;
            };
            prop_assert!(expected.run.is_some() || expected.wake_at.is_some());
            prop_assert_eq!(resumes, expected.run);
            prop_assert_eq!(resumes.map(|_| context.id), expected.run.map(|tid| registers[tid]));
            prop_assert_eq!(resumes.map(|_| context.words), expected.run.map(|tid| words[tid]));
            prop_assert_eq!(board.alarm.get(), expected.wake_at);
            current = expected.run;
        }
    }
}
