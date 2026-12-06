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

use dertos_core::config::{Access, Owner, Region, TaskConfig};
use dertos_core::kernel::{self, Event, SYS_SLEEP_UNTIL};
use dertos_core::task::{Task, TaskState};
use dertos_kernel::{Board, Halt, Kernel, Registers, Trap};
use dertos_model as model;
use proptest::prelude::*;

const TASKS: usize = 6;

/// A recipe for a task. The core's types can be neither printed nor
/// copied freely (nothing in the kernel needs it), so the tests generate
/// recipes and build the real values from them.
#[derive(Clone, Copy, Debug)]
struct TaskRecipe(u8, StateRecipe);

#[derive(Clone, Copy, Debug)]
enum StateRecipe {
    Runnable,
    Faulted,
    Sleeping(u64),
}

impl TaskRecipe {
    fn task(self) -> Task {
        let state = match self.1 {
            StateRecipe::Runnable => TaskState::Runnable,
            StateRecipe::Faulted => TaskState::Faulted,
            StateRecipe::Sleeping(wake_at) => TaskState::Sleeping(wake_at),
        };
        Task {
            priority: self.0,
            state,
        }
    }
}

fn any_task() -> impl Strategy<Value = TaskRecipe> {
    let state = prop_oneof![
        Just(StateRecipe::Runnable),
        Just(StateRecipe::Faulted),
        any::<u64>().prop_map(StateRecipe::Sleeping),
        (0..100u64).prop_map(StateRecipe::Sleeping),
    ];
    (0..4u8, state).prop_map(|(priority, state)| TaskRecipe(priority, state))
}

/// A recipe for an event.
#[derive(Clone, Copy, Debug)]
enum Recipe {
    Timer,
    Fault(usize),
    Sleep(usize, u64),
}

impl Recipe {
    fn event(self) -> Event {
        match self {
            Recipe::Timer => Event::Timer,
            Recipe::Fault(tid) => Event::Fault { tid },
            Recipe::Sleep(tid, wake_at) => Event::Sleep { tid, wake_at },
        }
    }
}

fn any_recipe() -> impl Strategy<Value = Recipe> {
    let tid = prop_oneof![0..TASKS + 2, any::<usize>()];
    let wake_at = prop_oneof![0..200u64, any::<u64>()];
    prop_oneof![
        Just(Recipe::Timer),
        tid.clone().prop_map(Recipe::Fault),
        (tid, wake_at).prop_map(|(tid, wake_at)| Recipe::Sleep(tid, wake_at)),
    ]
}

proptest! {
    // TESTS: REQ-KRN-002
    // TESTS: REQ-SCHED-001
    // TESTS: REQ-SCHED-002
    // TESTS: REQ-TIME-001
    // TESTS: REQ-TIME-002
    #[test]
    fn core_follows_the_model_through_a_sequence_of_events(
        tasks in prop::collection::vec(any_task(), 0..=TASKS),
        steps in prop::collection::vec((any_recipe(), 0..20u64), 0..40),
    ) {
        let mut core_tasks: Vec<Task> = tasks.iter().map(|recipe| recipe.task()).collect();
        let mut model_tasks = core_tasks.clone();
        let mut now = 0u64;
        for (recipe, pause) in steps {
            now += pause;
            let decided = kernel::step(&mut core_tasks, recipe.event(), now);
            let expected = model::step(&mut model_tasks, recipe.event(), now);
            prop_assert_eq!(decided.run, expected.run);
            prop_assert_eq!(decided.wake_at, expected.wake_at);
            prop_assert!(model::same_tasks(&core_tasks, &model_tasks));
        }
    }

    // TESTS: REQ-SYS-001
    #[test]
    fn syscall_decoding_follows_the_model(tid: usize, number in 0..3u32, argument: u64) {
        let decoded = kernel::syscall(tid, number, argument);
        prop_assert!(model::same_event(&decoded, &model::syscall(tid, number, argument)));
    }
}

/// The registers of a task in the test below: one number, and what a
/// system call passes.
#[derive(Clone, Copy)]
struct Saved {
    id: usize,
    call: (u32, u64),
}

impl Registers for Saved {
    fn syscall(&self) -> (u32, u64) {
        self.call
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
    Syscall(u32, u64),
    Timer,
    Fault,
    /// The timer interrupts a task whose stack pointer has left its stack.
    Stray,
}

fn any_action() -> impl Strategy<Value = Action> {
    let number = prop_oneof![4 => Just(SYS_SLEEP_UNTIL), 1 => any::<u32>()];
    let argument = prop_oneof![0..200u64, any::<u64>()];
    prop_oneof![
        6 => (number, argument).prop_map(|(number, argument)| Action::Syscall(number, argument)),
        3 => Just(Action::Timer),
        1 => Just(Action::Fault),
        1 => Just(Action::Stray),
    ]
}

proptest! {
    // TESTS: REQ-SHL-001
    // TESTS: REQ-CTX-001
    // TESTS: REQ-CTX-002
    #[test]
    fn kernel_glue_carries_out_what_the_model_decides(
        priorities in prop::array::uniform::<_, TASKS>(0..3u8),
        actions in prop::collection::vec((any_action(), 0..20u64), 1..60),
    ) {
        let tasks = priorities.map(|priority| Task { priority, state: TaskState::Runnable });
        // The registers of a task are one number here. It is unique and
        // changes every time the task is interrupted, so a mixed-up or
        // stale one is noticed.
        let mut registers: [usize; TASKS] = std::array::from_fn(|tid| 1000 * (tid + 1));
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
        let mut kernel = Kernel::boot(&board, &config, &regions, &[], |tid, _| {
            Some(Saved { id: registers[tid], call: (0, 0) })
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

            let nothing = (0, 0);
            let (trap, call, stack, event) = match (action, current) {
                (Action::Syscall(number, argument), Some(tid)) => (
                    Trap::Syscall,
                    (number, argument),
                    in_stack(tid),
                    model::syscall(tid, number, argument),
                ),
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
            let mut context = Saved { id, call };
            let expected = model::step(&mut model_tasks, event, now);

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
            prop_assert_eq!(board.alarm.get(), expected.wake_at);
            current = expected.run;
        }
    }
}
