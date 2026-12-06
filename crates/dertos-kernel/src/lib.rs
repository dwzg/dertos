//! DeRTOS kernel glue.
//!
//! This is the architecture-independent part of the shell. On every trap it
//! asks the board for the time, hands the event to the verified core
//! (`dertos-core`), and carries out the decision: program the timer and say
//! which task to resume. It makes no decisions of its own.
//!
//! The architecture crates turn hardware traps into [`Cause`] values and
//! switch stacks; a board supplies the clock through [`Board`].

#![no_std]
#![forbid(unsafe_code)]

pub use dertos_core::config;
use dertos_core::config::{Region, TaskConfig, validate};
use dertos_core::kernel::{Event, step, syscall};
pub use dertos_core::task::{Task, TaskState};

/// Why the kernel was entered.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cause {
    /// The running task made a system call.
    Syscall {
        /// The system call number.
        number: u32,
        /// Its argument.
        argument: u64,
    },
    /// The timer fired.
    Timer,
    /// The running code faulted.
    Fault,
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
}

/// What a board provides to the kernel.
pub trait Board {
    /// Returns the current kernel time in clock ticks. Never goes backwards.
    fn now(&mut self) -> u64;

    /// Arranges for a [`Cause::Timer`] trap no later than `wake_at`, or at
    /// any time if `wake_at` is `None`.
    fn set_alarm(&mut self, wake_at: Option<u64>);

    /// Called when the running task changes; `run` is `None` when the kernel
    /// starts to idle. For tracing. Does nothing by default.
    fn switched(&mut self, _now: u64, _run: Option<usize>) {}

    /// Called when the system cannot continue. A product enters its safe
    /// state here.
    fn halt(&mut self, reason: Halt) -> !;
}

/// The kernel: the task table, each task's saved stack pointer, and the
/// board it runs on.
pub struct Kernel<B: Board, const N: usize> {
    board: B,
    tasks: [Task; N],
    stack_pointers: [usize; N],
    current: Option<usize>,
}

impl<B: Board, const N: usize> Kernel<B, N> {
    /// Creates the kernel of the system that the two tables describe, or
    /// halts if the validator does not accept them.
    ///
    /// `init_stack` prepares a task for its first run: given the task's
    /// index and its stack region, it returns the stack pointer to start the
    /// task with, or `None` if the region cannot hold a stack. It is called
    /// only for a configuration that is valid, in which the region is
    /// private, writable memory of that task.
    // IMPLEMENTS: REQ-CFG-004
    pub fn boot(
        mut board: B,
        tasks: &[TaskConfig; N],
        regions: &[Region],
        mut init_stack: impl FnMut(usize, Region) -> Option<usize>,
    ) -> Self {
        if !validate(tasks, regions) {
            board.halt(Halt::BadConfig);
        }
        let mut stack_pointers = [0; N];
        for (tid, (task, stack_pointer)) in tasks.iter().zip(&mut stack_pointers).enumerate() {
            let stack = regions.get(task.stack).copied();
            *stack_pointer = match stack.and_then(|stack| init_stack(tid, stack)) {
                Some(stack_pointer) => stack_pointer,
                None => board.halt(Halt::BadConfig),
            };
        }
        Self {
            board,
            tasks: tasks.map(|task| Task {
                priority: task.priority,
                state: TaskState::Runnable,
            }),
            stack_pointers,
            current: None,
        }
    }

    /// Handles one trap.
    ///
    /// `stack_pointer` is the stack pointer of the interrupted task; it is
    /// ignored when no task was running. Returns the stack pointer of the
    /// task to resume, or `None` to idle until the next trap.
    // IMPLEMENTS: REQ-SHL-001
    // IMPLEMENTS: REQ-PORT-001
    pub fn enter(&mut self, cause: Cause, stack_pointer: usize) -> Option<usize> {
        let now = self.board.now();
        if let Some(saved) = self
            .current
            .and_then(|tid| self.stack_pointers.get_mut(tid))
        {
            *saved = stack_pointer;
        }
        let event = match (cause, self.current) {
            (Cause::Syscall { number, argument }, Some(tid)) => syscall(tid, number, argument),
            (Cause::Fault, Some(tid)) => Event::Fault { tid },
            (Cause::Fault, None) => self.board.halt(Halt::KernelFault),
            (Cause::Timer, _) | (Cause::Syscall { .. }, None) => Event::Timer,
        };

        let decision = step(&mut self.tasks, event, now);

        if decision.run.is_none() && decision.wake_at.is_none() {
            self.board.halt(Halt::NothingToRun);
        }
        self.board.set_alarm(decision.wake_at);
        if decision.run != self.current {
            self.board.switched(now, decision.run);
        }
        self.current = decision.run;
        decision
            .run
            .and_then(|tid| self.stack_pointers.get(tid).copied())
    }
}

#[cfg(test)]
mod tests {
    extern crate std;

    use super::*;
    use dertos_core::config::{Access, Owner};
    use dertos_core::kernel::SYS_SLEEP_UNTIL;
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

    /// A kernel for `TASKS`, whose stack pointers start at 100 and 200.
    fn boot(board: &mut TestBoard) -> Kernel<&mut TestBoard, 2> {
        Kernel::boot(board, &TASKS, &REGIONS, |tid, _| {
            [100, 200].get(tid).copied()
        })
    }

    fn sleep(wake_at: u64) -> Cause {
        Cause::Syscall {
            number: SYS_SLEEP_UNTIL,
            argument: wake_at,
        }
    }

    // TESTS: REQ-SHL-001
    #[test]
    fn runs_what_the_core_selects_and_programs_the_timer() {
        let mut board = TestBoard::default();
        let mut kernel = boot(&mut board);

        // Boot: the most urgent task starts with its initial stack pointer.
        assert_eq!(kernel.enter(Cause::Timer, 0), Some(100));
        // It sleeps: its stack pointer is saved and the other task runs.
        assert_eq!(kernel.enter(sleep(50), 96), Some(200));
        // That one sleeps longer: nothing to run, timer set for the earlier.
        assert_eq!(kernel.enter(sleep(80), 192), None);
        assert_eq!(kernel.board.alarm, Some(50));

        // The timer fires: the first task resumes where it stopped.
        kernel.board.now = 50;
        assert_eq!(kernel.enter(Cause::Timer, 0), Some(96));
        assert_eq!(kernel.board.alarm, Some(80));

        let expected = [(0, Some(0)), (0, Some(1)), (0, None), (50, Some(0))];
        assert_eq!(board.switches, expected);
    }

    // TESTS: REQ-SHL-001
    #[test]
    fn a_faulting_task_never_runs_again() {
        let mut board = TestBoard::default();
        let mut kernel = boot(&mut board);
        kernel.enter(Cause::Timer, 0);
        assert_eq!(kernel.enter(Cause::Fault, 96), Some(200));
        // The other task sleeps: the faulted one is not selected again.
        assert_eq!(kernel.enter(sleep(80), 192), None);
    }

    // TESTS: REQ-SHL-001
    #[test]
    fn the_timer_preempts_a_less_urgent_task() {
        let mut board = TestBoard::default();
        let mut kernel = boot(&mut board);
        kernel.enter(Cause::Timer, 0);
        assert_eq!(kernel.enter(sleep(50), 96), Some(200));

        // The timer interrupts the running task; its stack pointer is kept.
        kernel.board.now = 50;
        assert_eq!(kernel.enter(Cause::Timer, 180), Some(96));
        assert_eq!(kernel.enter(sleep(90), 96), Some(180));
    }

    // TESTS: REQ-SHL-001
    #[test]
    fn an_unknown_system_call_is_a_fault_of_the_caller() {
        let mut board = TestBoard::default();
        let mut kernel = boot(&mut board);
        kernel.enter(Cause::Timer, 0);
        assert_eq!(
            kernel.enter(
                Cause::Syscall {
                    number: 99,
                    argument: 0
                },
                96
            ),
            Some(200)
        );
        assert_eq!(kernel.enter(sleep(80), 192), None);
    }

    // TESTS: REQ-SHL-001
    #[test]
    #[should_panic(expected = "halt: NothingToRun")]
    fn halts_when_no_task_can_ever_run_again() {
        let mut board = TestBoard::default();
        let mut kernel = boot(&mut board);
        kernel.enter(Cause::Timer, 0);
        kernel.enter(Cause::Fault, 96);
        kernel.enter(Cause::Fault, 192);
    }

    // TESTS: REQ-CFG-004
    #[test]
    fn each_task_starts_on_the_stack_of_its_own_region() {
        let mut board = TestBoard::default();
        let mut seen = Vec::new();
        let mut kernel = Kernel::boot(&mut board, &TASKS, &REGIONS, |tid, stack| {
            seen.push((tid, stack.base, stack.size));
            Some(stack.base as usize)
        });
        assert_eq!(seen, [(0, 0x100, 0x100), (1, 0x200, 0x100)]);
        assert_eq!(kernel.enter(Cause::Timer, 0), Some(0x100));
        assert_eq!(kernel.enter(sleep(50), 0xF0), Some(0x200));
    }

    // TESTS: REQ-CFG-004
    #[test]
    #[should_panic(expected = "halt: BadConfig")]
    fn halts_on_a_configuration_that_the_validator_refuses() {
        // The second task's stack reaches into the first one's.
        let regions = [stack(0, 0x100), stack(1, 0x180)];
        let mut board = TestBoard::default();
        Kernel::boot(&mut board, &TASKS, &regions, |_, _| -> Option<usize> {
            unreachable!("no stack is touched before the configuration is known to be valid")
        });
    }

    // TESTS: REQ-CFG-004
    #[test]
    #[should_panic(expected = "halt: BadConfig")]
    fn halts_when_a_task_cannot_start_on_its_stack() {
        let mut board = TestBoard::default();
        Kernel::boot(&mut board, &TASKS, &REGIONS, |tid, _| {
            (tid == 0).then_some(100)
        });
    }
}
