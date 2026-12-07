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

use dertos_core::config::{
    Access, Budget, Channel, Interrupt, OnFault, Owner, Region, Signal, SleepState, TaskConfig,
};
use dertos_core::kernel::{
    self, Effect, Event, SYS_ENABLE, SYS_NOTIFY, SYS_RECEIVE, SYS_REPLY, SYS_RESTART, SYS_SEND,
    SYS_SLEEP_UNTIL,
};
use dertos_core::task::{Task, TaskState};
use dertos_kernel::{Board, Halt, Kernel, Mirror, NEVER, NOTIFIED, OK, Registers, Tables, Trap};
use dertos_model as model;
use proptest::prelude::*;

const TASKS: usize = 6;

/// A recipe for a task. The core's types can be neither printed nor
/// copied freely (nothing in the kernel needs it), so the tests generate
/// recipes and build the real values from them.
#[derive(Clone, Copy, Debug)]
struct TaskRecipe(u8, StateRecipe, u32, PolicyRecipe, usize, AccountRecipe);

/// A budget as ticks and period, if any, what is left of it and until when.
type AccountRecipe = (Option<(u64, u64)>, u64, u64);

fn budget(recipe: Option<(u64, u64)>) -> Option<Budget> {
    recipe.map(|(ticks, period)| Budget { ticks, period })
}

/// Any budget, also one that the validator refuses, and any account. Mostly
/// short enough to be used up and to begin anew between a few events.
fn any_account() -> impl Strategy<Value = AccountRecipe> {
    let short = (0..30u64, 0..60u64);
    let budget = prop_oneof![
        Just(None),
        short.prop_map(Some),
        any::<(u64, u64)>().prop_map(Some)
    ];
    let time = || prop_oneof![0..200u64, any::<u64>()];
    (budget, time(), time())
}

/// What the fault of a task means.
#[derive(Clone, Copy, Debug)]
enum PolicyRecipe {
    Stop,
    Halt,
    Report(usize, u32),
}

impl PolicyRecipe {
    fn on_fault(self) -> OnFault {
        match self {
            PolicyRecipe::Stop => OnFault::Stop,
            PolicyRecipe::Halt => OnFault::Halt,
            PolicyRecipe::Report(to, bits) => OnFault::Report { to, bits },
        }
    }
}

/// Any fault policy with a supervisor below `tasks`.
fn any_policy(tasks: usize) -> impl Strategy<Value = PolicyRecipe> {
    prop_oneof![
        Just(PolicyRecipe::Stop),
        Just(PolicyRecipe::Halt),
        (0..tasks, 0..8u32).prop_map(|(to, bits)| PolicyRecipe::Report(to, bits)),
    ]
}

#[derive(Clone, Copy, Debug)]
enum StateRecipe {
    Runnable,
    Faulted,
    Sleeping(u64),
    Receiving(Option<u64>),
    Sending(usize),
    Awaiting(usize),
}

impl TaskRecipe {
    fn task(self) -> Task {
        let state = match self.1 {
            StateRecipe::Runnable => TaskState::Runnable,
            StateRecipe::Faulted => TaskState::Faulted,
            StateRecipe::Sleeping(wake_at) => TaskState::Sleeping(wake_at),
            StateRecipe::Receiving(until) => TaskState::Receiving(until),
            StateRecipe::Sending(to) => TaskState::Sending(to),
            StateRecipe::Awaiting(to) => TaskState::Awaiting(to),
        };
        Task {
            priority: self.0,
            on_fault: self.3.on_fault(),
            depth: self.4,
            budget: budget(self.5.0),
            left: self.5.1,
            until: self.5.2,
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
        Just(StateRecipe::Receiving(None)),
        (0..100u64).prop_map(|until| StateRecipe::Receiving(Some(until))),
        (0..TASKS + 1).prop_map(StateRecipe::Sending),
        (0..TASKS + 1).prop_map(StateRecipe::Awaiting),
    ];
    let pending = prop_oneof![Just(0u32), 0..8u32, any::<u32>()];
    // Now and then the supervisor is a task that does not exist.
    let parts = (
        0..4u8,
        state,
        pending,
        any_policy(TASKS + 1),
        0..5usize,
        any_account(),
    );
    parts.prop_map(|(priority, state, pending, policy, depth, account)| {
        TaskRecipe(priority, state, pending, policy, depth, account)
    })
}

/// Up to three sleep states: how long waking from each takes. Mostly short
/// enough to matter between two events.
fn any_sleeps() -> impl Strategy<Value = Vec<u64>> {
    prop::collection::vec(prop_oneof![4 => 0..30u64, 1 => any::<u64>()], 0..=3)
}

fn sleeps(wakes: &[u64]) -> Vec<SleepState> {
    wakes
        .iter()
        .map(|wake| SleepState { wake: *wake })
        .collect()
}

/// A recipe for an event.
#[derive(Clone, Copy, Debug)]
enum Recipe {
    Timer,
    Fault(usize),
    Sleep(usize, u64),
    Send(usize, usize),
    Receive(usize, Option<u64>),
    Reply(usize, usize),
    Notify(usize, usize, u32),
    Enable(usize, u32),
    Interrupt(u32),
    Restart(usize, usize),
}

impl Recipe {
    fn event(self) -> Event {
        match self {
            Recipe::Timer => Event::Timer,
            Recipe::Fault(tid) => Event::Fault { tid },
            Recipe::Sleep(tid, wake_at) => Event::Sleep { tid, wake_at },
            Recipe::Send(tid, to) => Event::Send { tid, to },
            Recipe::Receive(tid, until) => Event::Receive { tid, until },
            Recipe::Reply(tid, to) => Event::Reply { tid, to },
            Recipe::Notify(tid, to, bits) => Event::Notify { tid, to, bits },
            Recipe::Enable(tid, line) => Event::Enable { tid, line },
            Recipe::Interrupt(line) => Event::Interrupt { line },
            Recipe::Restart(tid, task) => Event::Restart { tid, task },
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

/// The interrupt lines that the tests use, and one more.
const LINES: u32 = 4;

/// Which interrupt belongs to whom, and the notifications that it sets:
/// tasks that exist, and now and then one that does not, or no
/// notification, or a line for the second time.
fn any_owners() -> impl Strategy<Value = Vec<(u32, usize, u32)>> {
    prop::collection::vec((0..LINES, 0..TASKS + 1, 0..8u32), 0..6)
}

fn interrupts(owners: &[(u32, usize, u32)]) -> Vec<Interrupt> {
    let interrupt = |&(line, owner, bits)| Interrupt { line, owner, bits };
    owners.iter().map(interrupt).collect()
}

fn any_recipe() -> impl Strategy<Value = Recipe> {
    let tid = prop_oneof![0..TASKS + 2, any::<usize>()];
    let wake_at = prop_oneof![0..200u64, any::<u64>()];
    let to = prop_oneof![0..TASKS + 2, any::<usize>()];
    prop_oneof![
        Just(Recipe::Timer),
        tid.clone().prop_map(Recipe::Fault),
        (tid.clone(), wake_at.clone()).prop_map(|(tid, wake_at)| Recipe::Sleep(tid, wake_at)),
        (tid.clone(), to.clone()).prop_map(|(tid, to)| Recipe::Send(tid, to)),
        tid.clone().prop_map(|tid| Recipe::Receive(tid, None)),
        (tid.clone(), wake_at).prop_map(|(tid, until)| Recipe::Receive(tid, Some(until))),
        (tid.clone(), to.clone()).prop_map(|(tid, to)| Recipe::Reply(tid, to)),
        (tid.clone(), to.clone(), 0..8u32)
            .prop_map(|(tid, to, bits)| Recipe::Notify(tid, to, bits)),
        (tid.clone(), to).prop_map(|(tid, task)| Recipe::Restart(tid, task)),
        (tid, 0..LINES + 1).prop_map(|(tid, line)| Recipe::Enable(tid, line)),
        (0..LINES + 1).prop_map(Recipe::Interrupt),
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
    // TESTS: REQ-IPC-006
    // TESTS: REQ-NTF-001
    // TESTS: REQ-NTF-002
    // TESTS: REQ-IRQ-001
    // TESTS: REQ-IRQ-002
    // TESTS: REQ-SUP-001
    // TESTS: REQ-SUP-002
    // TESTS: REQ-SLP-001
    // TESTS: REQ-SLP-002
    // TESTS: REQ-SLP-003
    // TESTS: REQ-BUD-001
    // TESTS: REQ-BUD-002
    // TESTS: REQ-BUD-003
    // TESTS: REQ-BUD-004
    #[test]
    fn core_follows_the_model_through_a_sequence_of_events(
        tasks in prop::collection::vec(any_task(), 0..=TASKS),
        pairs in any_pairs(),
        grants in any_grants(),
        owners in any_owners(),
        wakes in any_sleeps(),
        steps in prop::collection::vec((any_recipe(), 0..20u64), 0..40),
    ) {
        let mut core_tasks: Vec<Task> = tasks.iter().map(|recipe| recipe.task()).collect();
        let mut model_tasks = core_tasks.clone();
        let (channels, signals) = (channels(&pairs), signals(&grants));
        let (interrupts, sleeps) = (interrupts(&owners), sleeps(&wakes));
        let tables = model::Tables {
            channels: &channels,
            signals: &signals,
            interrupts: &interrupts,
            sleeps: &sleeps,
        };
        let mut now = 0u64;
        for (recipe, pause) in steps {
            let last = now;
            now += pause;
            let decided = kernel::step(
                &mut core_tasks,
                &channels,
                &signals,
                &interrupts,
                &sleeps,
                recipe.event(),
                last,
                now,
            );
            let expected = model::step(&mut model_tasks, tables, recipe.event(), last, now);
            prop_assert_eq!(decided.run, expected.run);
            prop_assert_eq!(decided.wake_at, expected.wake_at);
            prop_assert_eq!(decided.sleep, expected.sleep);
            prop_assert!(model::same_effect(&decided.effect, &expected.effect));
            prop_assert!(model::same_tasks(&core_tasks, &model_tasks));
        }
    }

    // TESTS: REQ-SYS-001
    #[test]
    fn syscall_decoding_follows_the_model(
        tid: usize,
        number in 0..9u32,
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
#[derive(Clone, Copy, PartialEq)]
struct Saved {
    id: usize,
    words: [u32; 6],
}

impl Mirror for Saved {
    type Image = Self;

    fn mirror(self) -> Self {
        Self {
            id: !self.id,
            words: self.words.map(|word| !word),
        }
    }
}

impl Registers for Saved {
    fn words(&self) -> [u32; 6] {
        self.words
    }
    fn set_words(&mut self, words: [u32; 6]) {
        self.words = words;
    }
}

/// A board whose clock the test sets, and which records the alarm and
/// which interrupts are let through. The kernel holds a reference to it,
/// so the test can look at it meanwhile.
#[derive(Default)]
struct TestBoard {
    now: Cell<u64>,
    alarm: Cell<Option<u64>>,
    /// The interrupt line that a device raises, if one does.
    raised: Cell<Option<u32>>,
    /// The interrupt lines that are let through: one bit each.
    enabled: Cell<u32>,
    /// How deep the kernel last let the machine sleep.
    idle: Cell<Option<usize>>,
}

impl Board for &TestBoard {
    type Registers = Saved;

    fn start(&mut self, _: &[Region], tid: usize, _: Region) -> Option<Saved> {
        Some(Saved {
            id: 1000 * (tid + 1),
            words: [0; 6],
        })
    }
    fn now(&mut self) -> u64 {
        self.now.get()
    }
    fn set_alarm(&mut self, wake_at: Option<u64>) {
        self.alarm.set(wake_at);
    }
    fn claim(&mut self) -> Option<u32> {
        let line = self.raised.take()?;
        self.enabled.set(self.enabled.get() & !(1 << line));
        Some(line)
    }
    fn enable(&mut self, line: u32) {
        self.enabled.set(self.enabled.get() | 1 << line);
    }
    /// These systems have no code regions.
    fn read(&self, _: u32) -> u8 {
        0
    }
    fn idle(&mut self, depth: usize) {
        self.idle.set(Some(depth));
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
    /// A device raises this interrupt line.
    Interrupt(u32),
}

fn any_action() -> impl Strategy<Value = Action> {
    let number = prop_oneof![
        3 => Just(SYS_SLEEP_UNTIL),
        3 => Just(SYS_SEND),
        3 => Just(SYS_RECEIVE),
        3 => Just(SYS_REPLY),
        3 => Just(SYS_NOTIFY),
        3 => Just(SYS_ENABLE),
        3 => Just(SYS_RESTART),
        1 => any::<u32>(),
    ];
    let partner = prop_oneof![8 => 0..TASKS as u32 + 1, 1 => any::<u32>()];
    // The first word is also the low half of a time, the second its high;
    // and the first is the notifications to set, or the interrupt line.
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
        3 => (0..LINES).prop_map(Action::Interrupt),
    ]
}

proptest! {
    // TESTS: REQ-SHL-001
    // TESTS: REQ-CTX-001
    // TESTS: REQ-CTX-002
    // TESTS: REQ-IPC-005
    // TESTS: REQ-NTF-004
    // TESTS: REQ-IRQ-003
    // TESTS: REQ-SUP-003
    // TESTS: REQ-SLP-004
    // TESTS: REQ-BUD-005
    #[test]
    fn kernel_glue_carries_out_what_the_model_decides(
        priorities in prop::array::uniform::<_, TASKS>(0..3u8),
        policies in prop::array::uniform::<_, TASKS>(any_policy(TASKS)),
        depths in prop::array::uniform::<_, TASKS>(0..5usize),
        // A budget that the validator accepts: its period is no shorter.
        budgets in prop::array::uniform::<_, TASKS>(prop::option::of(
            (1..30u64, 0..60u64).prop_map(|(ticks, more)| (ticks, ticks + more)),
        )),
        wakes in any_sleeps(),
        pairs in prop::collection::vec((0..TASKS, 0..TASKS), 0..16),
        grants in prop::collection::vec((0..TASKS, 0..TASKS, 0..8u32), 0..16),
        owners in any_owners(),
        actions in prop::collection::vec((any_action(), 0..20u64), 1..80),
    ) {
        let tasks: [Task; TASKS] = std::array::from_fn(|tid| Task {
            priority: priorities[tid],
            on_fault: policies[tid].on_fault(),
            depth: depths[tid],
            budget: budget(budgets[tid]),
            left: 0,
            until: 0,
            state: TaskState::Runnable,
            pending: 0,
        });
        // The registers of a task are one number here. It is unique and
        // changes every time the task is interrupted, so a mixed-up or
        // stale one is noticed.
        let fresh = |tid: usize| 1000 * (tid + 1);
        let mut registers: [usize; TASKS] = std::array::from_fn(fresh);
        // The six words that each task finds when it continues.
        let mut words = [[0u32; 6]; TASKS];
        // Of the pairs of tasks, those that may be channels.
        let permitted: Vec<_> = pairs
            .into_iter()
            .filter(|(from, to)| priorities[*to] < priorities[*from])
            .collect();
        let (channels, signals) = (channels(&permitted), signals(&grants));
        let (interrupts, sleeps) = (interrupts(&owners), sleeps(&wakes));
        let tables = model::Tables {
            channels: &channels,
            signals: &signals,
            interrupts: &interrupts,
            sleeps: &sleeps,
        };
        // The interrupt lines that are let through: at first, every line
        // of the table.
        let mut enabled = owners.iter().fold(0, |lines, (line, ..)| lines | 1u32 << line);
        let mut model_tasks = tasks;
        let mut current: Option<usize> = None;

        let board = TestBoard::default();
        // A stack of its own for each task makes the configuration valid:
        // no task is more critical than another, so any fault policy is.
        let config: [TaskConfig; TASKS] = std::array::from_fn(|tid| TaskConfig {
            priority: priorities[tid],
            criticality: 0,
            stack: tid,
            on_fault: policies[tid].on_fault(),
            depth: depths[tid],
            budget: budget(budgets[tid]),
        });
        let regions: [Region; TASKS] = std::array::from_fn(|tid| Region {
            owner: Owner::Task(tid),
            base: 0x100 * (tid as u32 + 1),
            size: 0x100,
            access: Access::ReadWrite,
            shared: false,
        });
        let system = Tables {
            tasks: &config,
            regions: &regions,
            channels: &channels,
            signals: &signals,
            interrupts: &interrupts,
            sleeps: &sleeps,
            check: NEVER,
        };
        let mut kernel = Kernel::boot(&board, system);
        prop_assert_eq!(board.enabled.get(), enabled);
        // A position in the stack of a task, and one in no stack.
        let in_stack = |tid: usize| {
            let base = u64::from(regions[tid].base);
            base..base
        };
        let stray = 0..0;

        // The first entry is the boot: the timer, with no task running.
        let boot = [(Action::Timer, 0)];
        for (action, pause) in boot.into_iter().chain(actions) {
            let last = board.now.get();
            let now = last + pause;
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
                // A line that is held back interrupts nothing: see below.
                (Action::Interrupt(line), _) if enabled & 1 << line != 0 => {
                    board.raised.set(Some(line));
                    enabled &= !(1 << line);
                    let stack = current.map_or(stray.clone(), in_stack);
                    (Trap::Interrupt, nothing, stack, Event::Interrupt { line })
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
            let expected = model::step(&mut model_tasks, tables, event, last, now);
            // What is handed to a task replaces its words, and a task that
            // is restarted has the registers that it started with; nothing
            // else changes any.
            match expected.effect {
                Effect::Nothing | Effect::Halt => {}
                Effect::Restart { task } => {
                    registers[task] = fresh(task);
                    words[task] = nothing;
                }
                Effect::Enable { line } => enabled |= 1 << line,
                Effect::Message { from, to } => {
                    let [_, _, message @ ..] = words[from];
                    let [first, second, third, fourth] = message;
                    words[to] = [OK, from as u32, first, second, third, fourth];
                }
                Effect::Notification { to, bits } => {
                    words[to] = [NOTIFIED, 0, bits, 0, 0, 0];
                }
            }

            board.idle.set(None);
            let entered = catch_unwind(AssertUnwindSafe(|| {
                kernel.enter(trap, &mut context, stack)
            }));
            // The kernel halts when the fault of a task means that, and
            // when the model says that nothing can run again; never else.
            let halts = match expected.effect {
                Effect::Halt => Some(Halt::TaskFault),
                _ if expected.sleep.is_none() => Some(Halt::NothingToRun),
                _ => None,
            };
            let resumes = match entered {
                Ok(resumes) => resumes,
                Err(reason) => {
                    prop_assert_eq!(reason.downcast_ref::<Halt>().copied(), halts);
                    break;
                }
            };
            prop_assert_eq!(halts, None);
            prop_assert_eq!(resumes, expected.run);
            prop_assert_eq!(resumes.map(|_| context.id), expected.run.map(|tid| registers[tid]));
            prop_assert_eq!(resumes.map(|_| context.words), expected.run.map(|tid| words[tid]));
            prop_assert_eq!(board.alarm.get(), expected.wake_at);
            // The board is told how deep to sleep exactly when no task
            // runs.
            prop_assert_eq!(board.idle.get(), expected.sleep.filter(|_| resumes.is_none()));
            prop_assert_eq!(board.enabled.get(), enabled);
            current = expected.run;
        }
    }
}
