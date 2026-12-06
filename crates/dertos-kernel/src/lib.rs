//! DeRTOS kernel glue.
//!
//! This is the architecture-independent part of the shell. On every trap it
//! keeps the registers of the interrupted task, asks the board for the
//! time, hands the event to the verified core (`dertos-core`), and carries
//! out the decision: program the timer and hand back the registers of the
//! task to resume. It makes no decisions of its own.
//!
//! Before it uses its own state, it checks that the state is one that the
//! core can have left (ADR 0010). The state is therefore kept as plain
//! numbers, so that whatever a hardware fault has made of it can be
//! examined.
//!
//! The architecture crates turn hardware traps into [`Trap`] values and
//! save and restore registers, which the kernel keeps in its own memory
//! ([`Registers`]); a board supplies the clock through [`Board`]. The
//! kernel reads nothing from the memory of a task.

#![no_std]
#![forbid(unsafe_code)]

use core::ops::Range;
pub use dertos_core::config;

use dertos_core::config::{Access, Channel, Owner, Region, TaskConfig, stack_holds, validate};
use dertos_core::kernel::{Event, consistent, step, syscall};
use dertos_core::task::{Stored, restore, store};
pub use dertos_core::task::{Task, TaskState};

/// Why the processor entered the kernel.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Trap {
    /// The running task made a system call.
    Syscall,
    /// The timer fired.
    Timer,
    /// The running code faulted.
    Fault,
}

/// The registers of an interrupted task, as an architecture saves them in
/// kernel memory.
pub trait Registers: Copy {
    /// The number and the argument of the system call that the task makes.
    fn syscall(&self) -> (u32, u64);
}

/// The regions of task `tid`: the memory it may use, and how.
// IMPLEMENTS: REQ-MPU-005
pub fn regions_of(regions: &[Region], tid: usize) -> impl Iterator<Item = &Region> {
    let owned = move |region: &&Region| matches!(region.owner, Owner::Task(owner) if owner == tid);
    regions.iter().filter(owned)
}

/// Where task `tid` starts: the first address of its code, which is the
/// region that it may execute. `None` if it has no such region.
// IMPLEMENTS: REQ-TSK-001
pub fn entry_of(regions: &[Region], tid: usize) -> Option<u32> {
    let mut code =
        regions_of(regions, tid).filter(|region| matches!(region.access, Access::ReadExecute));
    code.next().map(|region| region.base)
}

/// Why the system cannot continue.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Halt {
    /// Every task has faulted and none is waiting, so none can run again.
    NothingToRun,
    /// Code outside any task faulted: a failure of the kernel itself.
    KernelFault,
    /// The configuration does not keep tasks apart, or gives a task a stack
    /// it cannot start on. No task has run.
    BadConfig,
    /// The kernel's state is not one that the kernel can have left: its
    /// memory has changed by a fault of the hardware, or by an attack on it.
    StateCorrupt,
}

/// What `current` holds while no task runs. No task has this index.
const IDLE: usize = usize::MAX;

/// What a board provides to the kernel.
pub trait Board {
    /// Returns the current kernel time in clock ticks. Never goes backwards.
    fn now(&mut self) -> u64;

    /// Arranges for a [`Trap::Timer`] trap no later than `wake_at`, or at
    /// any time if `wake_at` is `None`.
    fn set_alarm(&mut self, wake_at: Option<u64>);

    /// Called when the running task changes; `run` is `None` when the kernel
    /// starts to idle. For tracing. Does nothing by default.
    fn switched(&mut self, _now: u64, _run: Option<usize>) {}

    /// Called when the system cannot continue. A product enters its safe
    /// state here.
    fn halt(&mut self, reason: Halt) -> !;
}

/// The kernel: the configuration, the state of each task, the saved
/// registers of each task (a `C`, which the architecture defines), and the
/// board it runs on.
pub struct Kernel<'a, B: Board, C: Registers, const N: usize> {
    board: B,
    config: &'a [TaskConfig; N],
    regions: &'a [Region],
    /// The state of each task, in the form that can be examined.
    states: [Stored; N],
    contexts: [C; N],
    /// The task that runs, or [`IDLE`].
    current: usize,
    /// When the kernel was last entered.
    last: u64,
}

impl<'a, B: Board, C: Registers, const N: usize> Kernel<'a, B, C, N> {
    /// Creates the kernel of the system that the three tables describe, or
    /// halts if the validator does not accept them.
    ///
    /// `start` prepares a task for its first run: given the task's index and
    /// its stack region, it returns the registers to start the task with, or
    /// `None` if the region cannot hold a stack. It is called only for a
    /// configuration that is valid, in which the region is private, writable
    /// memory of that task.
    // IMPLEMENTS: REQ-CFG-004
    pub fn boot(
        mut board: B,
        config: &'a [TaskConfig; N],
        regions: &'a [Region],
        channels: &[Channel],
        mut start: impl FnMut(usize, Region) -> Option<C>,
    ) -> Self {
        if !validate(config, regions, channels) {
            board.halt(Halt::BadConfig);
        }
        let contexts = core::array::from_fn(|tid| {
            let stack = config.get(tid).and_then(|task| regions.get(task.stack));
            match stack.and_then(|stack| start(tid, *stack)) {
                Some(context) => context,
                None => board.halt(Halt::BadConfig),
            }
        });
        Self {
            board,
            config,
            regions,
            // Every task is due at time zero and none runs: a state that
            // the check at the first entry accepts, and that the first
            // entry turns into every task being runnable.
            states: [store(TaskState::Sleeping(0)); N],
            contexts,
            current: IDLE,
            last: 0,
        }
    }

    /// The task table that the kernel left at its last entry, and the task
    /// that has run since. Halts if what is stored is not what the kernel
    /// can have left.
    // IMPLEMENTS: REQ-KRN-003
    fn resume(&mut self) -> ([Task; N], Option<usize>) {
        let mut tasks = self.config.map(|task| Task {
            priority: task.priority,
            state: TaskState::Faulted,
        });
        for (task, stored) in tasks.iter_mut().zip(&self.states) {
            match restore(*stored) {
                Some(state) => task.state = state,
                None => self.board.halt(Halt::StateCorrupt),
            }
        }
        let current = (self.current != IDLE).then_some(self.current);
        if !consistent(&tasks, current, self.last) {
            self.board.halt(Halt::StateCorrupt);
        }
        (tasks, current)
    }

    /// Handles one trap.
    ///
    /// `context` holds the registers of the interrupted task; it is ignored
    /// when no task was running. `stack` is the part of that task's stack
    /// that the kernel relies on: where its stack pointer is, and what the
    /// processor has saved there.
    ///
    /// Returns the task to resume, whose registers are then in `context`,
    /// or `None` if the processor is to idle until the next trap.
    // IMPLEMENTS: REQ-SHL-001
    // IMPLEMENTS: REQ-PORT-001
    // IMPLEMENTS: REQ-CTX-001
    // IMPLEMENTS: REQ-CTX-002
    // IMPLEMENTS: REQ-KRN-003
    pub fn enter(&mut self, trap: Trap, context: &mut C, stack: Range<u64>) -> Option<usize> {
        let now = self.board.now();
        let (mut tasks, current) = self.resume();
        if let Some(saved) = current.and_then(|tid| self.contexts.get_mut(tid)) {
            *saved = *context;
        }
        let event = match (current, trap) {
            (Some(tid), _)
                if !stack_holds(self.config, self.regions, tid, stack.start, stack.end) =>
            {
                Event::Fault { tid }
            }
            (Some(tid), Trap::Syscall) => {
                let (number, argument) = context.syscall();
                syscall(tid, number, argument)
            }
            (Some(tid), Trap::Fault) => Event::Fault { tid },
            (None, Trap::Fault) => self.board.halt(Halt::KernelFault),
            (_, Trap::Timer) | (None, Trap::Syscall) => Event::Timer,
        };

        let decision = step(&mut tasks, event, now);
        self.states = tasks.map(|task| store(task.state));
        self.last = now;
        self.current = decision.run.unwrap_or(IDLE);

        if decision.run.is_none() && decision.wake_at.is_none() {
            self.board.halt(Halt::NothingToRun);
        }
        self.board.set_alarm(decision.wake_at);
        if decision.run != current {
            self.board.switched(now, decision.run);
        }
        let next = decision.run.and_then(|tid| self.contexts.get(tid))?;
        *context = *next;
        decision.run
    }
}

#[cfg(test)]
#[allow(
    clippy::arithmetic_side_effects,
    reason = "Overflow checks are on, so an overflow here fails the test"
)]
mod tests {
    extern crate std;

    use super::*;
    use dertos_core::config::Access;
    use dertos_core::kernel::SYS_SLEEP_UNTIL;
    use std::panic::{AssertUnwindSafe, catch_unwind};
    use std::string::String;
    use std::vec::Vec;

    /// A board with a hand-set clock that records what the kernel asks of it.
    #[derive(Default)]
    struct TestBoard {
        now: u64,
        alarm: Option<u64>,
        switches: Vec<(u64, Option<usize>)>,
    }

    impl Board for &mut TestBoard {
        fn now(&mut self) -> u64 {
            self.now
        }
        fn set_alarm(&mut self, wake_at: Option<u64>) {
            self.alarm = wake_at;
        }
        fn switched(&mut self, now: u64, run: Option<usize>) {
            self.switches.push((now, run));
        }
        fn halt(&mut self, reason: Halt) -> ! {
            panic!("halt: {reason:?}")
        }
    }

    /// Two tasks, the first more urgent, each with a stack of its own.
    const TASKS: [TaskConfig; 2] = [task(0, 0), task(1, 1)];
    const REGIONS: [Region; 2] = [stack(0, 0x100), stack(1, 0x200)];

    const fn task(priority: u8, stack: usize) -> TaskConfig {
        TaskConfig {
            priority,
            criticality: 0,
            stack,
        }
    }

    const fn stack(tid: usize, base: u32) -> Region {
        Region {
            owner: Owner::Task(tid),
            base,
            size: 0x100,
            access: Access::ReadWrite,
            shared: false,
        }
    }

    /// In these tests the registers of a task are its stack pointer and
    /// what a system call passes.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    struct Context {
        stack_pointer: u64,
        call: (u32, u64),
    }

    impl Registers for Context {
        fn syscall(&self) -> (u32, u64) {
            self.call
        }
    }

    const fn at(stack_pointer: u64) -> Context {
        Context {
            stack_pointer,
            call: (0, 0),
        }
    }

    type TestKernel<'a> = Kernel<'a, &'a mut TestBoard, Context, 2>;

    /// A kernel for `TASKS`, each starting at the top of its stack.
    fn boot(board: &mut TestBoard) -> TestKernel<'_> {
        Kernel::boot(board, &TASKS, &REGIONS, &[], |_, stack| {
            Some(at(u64::from(stack.base) + u64::from(stack.size)))
        })
    }

    /// Enters the kernel as an architecture does: the eight bytes above the
    /// stack pointer are what the kernel relies on. Returns the stack
    /// pointer of the task that resumes.
    fn enter(kernel: &mut TestKernel, trap: Trap, context: Context) -> Option<u64> {
        let mut context = context;
        let stack = context.stack_pointer..context.stack_pointer + 8;
        let resumes = kernel.enter(trap, &mut context, stack);
        resumes.map(|_| context.stack_pointer)
    }

    /// The running task, its stack pointer at `stack_pointer`, sleeps.
    fn sleep(kernel: &mut TestKernel, stack_pointer: u64, wake_at: u64) -> Option<u64> {
        let context = Context {
            stack_pointer,
            call: (SYS_SLEEP_UNTIL, wake_at),
        };
        enter(kernel, Trap::Syscall, context)
    }

    // TESTS: REQ-SHL-001
    // TESTS: REQ-CTX-001
    #[test]
    fn runs_what_the_core_selects_and_programs_the_timer() {
        let mut board = TestBoard::default();
        let mut kernel = boot(&mut board);

        // Boot: the most urgent task starts with its initial registers.
        assert_eq!(enter(&mut kernel, Trap::Timer, at(0)), Some(0x200));
        // It sleeps: its registers are kept and the other task runs.
        assert_eq!(sleep(&mut kernel, 0x1F0, 50), Some(0x300));
        // That one sleeps longer: nothing to run, timer set for the earlier.
        assert_eq!(sleep(&mut kernel, 0x2E0, 80), None);
        assert_eq!(kernel.board.alarm, Some(50));

        // The timer fires: the first task resumes where it stopped.
        kernel.board.now = 50;
        assert_eq!(enter(&mut kernel, Trap::Timer, at(0)), Some(0x1F0));
        assert_eq!(kernel.board.alarm, Some(80));

        let expected = [(0, Some(0)), (0, Some(1)), (0, None), (50, Some(0))];
        assert_eq!(board.switches, expected);
    }

    // TESTS: REQ-CTX-001
    #[test]
    fn a_task_resumes_with_all_the_registers_it_was_interrupted_with() {
        let mut board = TestBoard::default();
        let mut kernel = boot(&mut board);
        enter(&mut kernel, Trap::Timer, at(0));

        let interrupted = Context {
            stack_pointer: 0x1F0,
            call: (SYS_SLEEP_UNTIL, 50),
        };
        let mut context = interrupted;
        let resumes = kernel.enter(Trap::Syscall, &mut context, 0x1F0..0x1F8);
        assert_eq!((resumes, context), (Some(1), at(0x300)));
        kernel.board.now = 50;
        let resumes = kernel.enter(Trap::Timer, &mut context, 0x300..0x308);
        assert_eq!((resumes, context), (Some(0), interrupted));
    }

    // TESTS: REQ-SHL-001
    #[test]
    fn a_faulting_task_never_runs_again() {
        let mut board = TestBoard::default();
        let mut kernel = boot(&mut board);
        enter(&mut kernel, Trap::Timer, at(0));
        assert_eq!(enter(&mut kernel, Trap::Fault, at(0x1F0)), Some(0x300));
        // The other task sleeps: the faulted one is not selected again.
        assert_eq!(sleep(&mut kernel, 0x2E0, 80), None);
    }

    // TESTS: REQ-SHL-001
    #[test]
    fn the_timer_preempts_a_less_urgent_task() {
        let mut board = TestBoard::default();
        let mut kernel = boot(&mut board);
        enter(&mut kernel, Trap::Timer, at(0));
        assert_eq!(sleep(&mut kernel, 0x1F0, 50), Some(0x300));

        // The timer interrupts the running task; its registers are kept.
        kernel.board.now = 50;
        assert_eq!(enter(&mut kernel, Trap::Timer, at(0x2C0)), Some(0x1F0));
        assert_eq!(sleep(&mut kernel, 0x1F0, 90), Some(0x2C0));
    }

    // TESTS: REQ-SHL-001
    #[test]
    fn an_unknown_system_call_is_a_fault_of_the_caller() {
        let mut board = TestBoard::default();
        let mut kernel = boot(&mut board);
        enter(&mut kernel, Trap::Timer, at(0));
        let unknown = Context {
            stack_pointer: 0x1F0,
            call: (99, 0),
        };
        assert_eq!(enter(&mut kernel, Trap::Syscall, unknown), Some(0x300));
        assert_eq!(sleep(&mut kernel, 0x2E0, 80), None);
    }

    // TESTS: REQ-CTX-002
    #[test]
    fn a_task_whose_stack_pointer_has_left_its_stack_is_stopped() {
        // Just below the stack, just above it, and in the other task's.
        for stack_pointer in [0xFF, 0x1F9, 0x280] {
            let mut board = TestBoard::default();
            let mut kernel = boot(&mut board);
            enter(&mut kernel, Trap::Timer, at(0));
            // Whatever the trap: the task is stopped and the other one runs.
            assert_eq!(
                enter(&mut kernel, Trap::Timer, at(stack_pointer)),
                Some(0x300)
            );
            assert_eq!(sleep(&mut kernel, 0x2E0, 80), None);
        }
    }

    // TESTS: REQ-CTX-002
    #[test]
    fn a_system_call_made_with_a_stray_stack_pointer_is_not_carried_out() {
        let mut board = TestBoard::default();
        let mut kernel = boot(&mut board);
        enter(&mut kernel, Trap::Timer, at(0));
        // Task 0 asks to sleep, with its stack pointer in the stack of
        // task 1.
        assert_eq!(sleep(&mut kernel, 0x280, 50), Some(0x300));
        // It is stopped, not asleep: nothing waits for time 50.
        assert_eq!(sleep(&mut kernel, 0x2E0, 80), None);
        assert_eq!(kernel.board.alarm, Some(80));
    }

    // TESTS: REQ-CTX-002
    #[test]
    fn the_stack_may_be_used_up_to_both_ends() {
        let mut board = TestBoard::default();
        let mut kernel = boot(&mut board);
        enter(&mut kernel, Trap::Timer, at(0));
        // Full: the stack pointer at its base. The task keeps running.
        assert_eq!(enter(&mut kernel, Trap::Timer, at(0x100)), Some(0x100));
        // Empty but for what the kernel relies on.
        assert_eq!(enter(&mut kernel, Trap::Timer, at(0x1F8)), Some(0x1F8));
    }

    // TESTS: REQ-SHL-001
    #[test]
    #[should_panic(expected = "halt: NothingToRun")]
    fn halts_when_no_task_can_ever_run_again() {
        let mut board = TestBoard::default();
        let mut kernel = boot(&mut board);
        enter(&mut kernel, Trap::Timer, at(0));
        enter(&mut kernel, Trap::Fault, at(0x1F0));
        enter(&mut kernel, Trap::Fault, at(0x2F0));
    }

    // TESTS: REQ-SHL-001
    #[test]
    #[should_panic(expected = "halt: KernelFault")]
    fn halts_on_a_fault_outside_any_task() {
        let mut board = TestBoard::default();
        let mut kernel = boot(&mut board);
        enter(&mut kernel, Trap::Fault, at(0));
    }

    // TESTS: REQ-CFG-004
    #[test]
    fn each_task_starts_on_the_stack_of_its_own_region() {
        let mut board = TestBoard::default();
        let mut seen = Vec::new();
        let mut kernel: TestKernel =
            Kernel::boot(&mut board, &TASKS, &REGIONS, &[], |tid, stack| {
                seen.push((tid, stack.base, stack.size));
                Some(at(u64::from(stack.base)))
            });
        assert_eq!(seen, [(0, 0x100, 0x100), (1, 0x200, 0x100)]);
        assert_eq!(enter(&mut kernel, Trap::Timer, at(0)), Some(0x100));
        assert_eq!(sleep(&mut kernel, 0x100, 50), Some(0x200));
    }

    // TESTS: REQ-CFG-004
    #[test]
    #[should_panic(expected = "halt: BadConfig")]
    fn halts_on_a_configuration_that_the_validator_refuses() {
        // The second task's stack reaches into the first one's.
        let regions = [stack(0, 0x100), stack(1, 0x180)];
        let mut board = TestBoard::default();
        let _: TestKernel = Kernel::boot(&mut board, &TASKS, &regions, &[], |_, _| {
            unreachable!("no stack is touched before the configuration is known to be valid")
        });
    }

    // TESTS: REQ-CFG-004
    // TESTS: REQ-CFG-007
    #[test]
    #[should_panic(expected = "halt: BadConfig")]
    fn halts_when_a_task_may_send_to_a_less_urgent_one() {
        let channels = [Channel { from: 0, to: 1 }];
        let mut board = TestBoard::default();
        let _: TestKernel = Kernel::boot(&mut board, &TASKS, &REGIONS, &channels, |_, _| {
            unreachable!("no stack is touched before the configuration is known to be valid")
        });
    }

    // TESTS: REQ-CFG-004
    #[test]
    #[should_panic(expected = "halt: BadConfig")]
    fn halts_when_a_task_cannot_start_on_its_stack() {
        let mut board = TestBoard::default();
        let _: TestKernel = Kernel::boot(&mut board, &TASKS, &REGIONS, &[], |tid, _| {
            (tid == 0).then_some(at(0))
        });
    }

    // TESTS: REQ-MPU-005
    #[test]
    fn the_regions_of_a_task_are_those_it_owns() {
        let kernel = Region {
            owner: Owner::Kernel,
            ..stack(0, 0)
        };
        let regions = [kernel, stack(1, 0x100), stack(0, 0x200), stack(1, 0x300)];
        let bases = |tid| {
            regions_of(&regions, tid)
                .map(|region| region.base)
                .collect::<Vec<_>>()
        };
        assert_eq!(bases(0), [0x200]);
        assert_eq!(bases(1), [0x100, 0x300]);
        assert_eq!(bases(2), []);
    }

    // TESTS: REQ-TSK-001
    #[test]
    fn a_task_starts_where_its_code_starts() {
        let code = |tid, base| Region {
            access: Access::ReadExecute,
            ..stack(tid, base)
        };
        let constants = Region {
            access: Access::ReadOnly,
            ..stack(1, 0x800)
        };
        let regions = [
            stack(0, 0x100),
            code(1, 0x900),
            constants,
            code(0, 0x400),
            stack(1, 0x200),
        ];
        assert_eq!(entry_of(&regions, 0), Some(0x400));
        assert_eq!(entry_of(&regions, 1), Some(0x900));
        // A task with nothing to execute, and one that does not exist.
        assert_eq!(entry_of(&REGIONS, 0), None);
        assert_eq!(entry_of(&regions, 2), None);
    }

    /// Task 0 sleeps until 50 and task 1 runs, or sleeps until 60 if `idle`:
    /// the state that the kernel left at time 10. Then `damage` is done to
    /// it, and the timer fires at time 20. Returns whether the kernel halted
    /// because of what it found; if not, it must carry on as if nothing had
    /// been done.
    fn notices(idle: bool, damage: impl FnOnce(&mut TestKernel)) -> bool {
        let mut board = TestBoard::default();
        let mut kernel = boot(&mut board);
        enter(&mut kernel, Trap::Timer, at(0));
        kernel.board.now = 10;
        sleep(&mut kernel, 0x1F0, 50);
        if idle {
            sleep(&mut kernel, 0x2F0, 60);
        }
        damage(&mut kernel);
        kernel.board.now = 20;
        let entry = AssertUnwindSafe(|| enter(&mut kernel, Trap::Timer, at(0x2F0)));
        match catch_unwind(entry) {
            Ok(resumes) => {
                assert_eq!(resumes, (!idle).then_some(0x2F0));
                false
            }
            Err(halt) => {
                assert_eq!(
                    halt.downcast_ref::<String>().map(String::as_str),
                    Some("halt: StateCorrupt")
                );
                true
            }
        }
    }

    // TESTS: REQ-KRN-003
    #[test]
    fn a_state_that_the_kernel_left_is_accepted() {
        assert!(!notices(false, |_| ()));
        assert!(!notices(true, |_| ()));
    }

    // TESTS: REQ-KRN-003
    #[test]
    fn a_changed_bit_in_the_kind_of_a_state_halts_the_system() {
        for tid in 0..TASKS.len() {
            for bit in 0..u8::BITS {
                assert!(notices(false, |kernel| kernel.states[tid].kind ^= 1 << bit));
                assert!(notices(true, |kernel| kernel.states[tid].kind ^= 1 << bit));
            }
        }
    }

    // TESTS: REQ-KRN-003
    #[test]
    fn a_changed_bit_in_the_running_task_halts_the_system() {
        for bit in 0..usize::BITS {
            assert!(notices(false, |kernel| kernel.current ^= 1 << bit));
            assert!(notices(true, |kernel| kernel.current ^= 1 << bit));
        }
    }

    // TESTS: REQ-KRN-003
    #[test]
    fn a_state_that_the_scheduler_would_not_have_left_halts_the_system() {
        // The task that runs has faulted, or sleeps; the more urgent task
        // that sleeps is runnable; a task runs while none is runnable.
        assert!(notices(false, |kernel| kernel.states[1] = store(TaskState::Faulted)));
        assert!(notices(false, |kernel| kernel.states[1] =
            store(TaskState::Sleeping(70))));
        assert!(notices(false, |kernel| kernel.states[0] =
            store(TaskState::Runnable)));
        assert!(notices(true, |kernel| kernel.current = 1));
        assert!(notices(true, |kernel| kernel.states[1] = store(TaskState::Runnable)));
    }

    // TESTS: REQ-KRN-003
    #[test]
    fn a_time_that_the_kernel_would_not_have_left_halts_the_system() {
        // A task sleeps until a time that had passed at the last entry.
        assert!(notices(false, |kernel| kernel.states[0].time = 9));
        assert!(notices(false, |kernel| kernel.last = 51));
        assert!(!notices(false, |kernel| kernel.last = 50));
        // A task that does not sleep has a time.
        assert!(notices(false, |kernel| kernel.states[1].time = 1));
    }
}
