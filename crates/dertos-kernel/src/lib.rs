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
    /// Creates a kernel for `tasks`. `stack_pointers[i]` is the stack pointer
    /// to resume task `i` with for the first time.
    pub const fn new(board: B, tasks: [Task; N], stack_pointers: [usize; N]) -> Self {
        Self {
            board,
            tasks,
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

    const TASKS: [Task; 2] = [
        Task {
            priority: 0,
            state: TaskState::Runnable,
        },
        Task {
            priority: 1,
            state: TaskState::Runnable,
        },
    ];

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
        let mut kernel = Kernel::new(&mut board, TASKS, [100, 200]);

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
        let mut kernel = Kernel::new(&mut board, TASKS, [100, 200]);
        kernel.enter(Cause::Timer, 0);
        assert_eq!(kernel.enter(Cause::Fault, 96), Some(200));
        // The other task sleeps: the faulted one is not selected again.
        assert_eq!(kernel.enter(sleep(80), 192), None);
    }

    // TESTS: REQ-SHL-001
    #[test]
    fn the_timer_preempts_a_less_urgent_task() {
        let mut board = TestBoard::default();
        let mut kernel = Kernel::new(&mut board, TASKS, [100, 200]);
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
        let mut kernel = Kernel::new(&mut board, TASKS, [100, 200]);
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
        let mut kernel = Kernel::new(&mut board, TASKS, [100, 200]);
        kernel.enter(Cause::Timer, 0);
        kernel.enter(Cause::Fault, 96);
        kernel.enter(Cause::Fault, 192);
    }
}
