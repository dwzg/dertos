//! DeRTOS kernel glue.
//!
//! This is the architecture-independent part of the shell. On every trap it
//! keeps the registers of the interrupted task, asks the board for the
//! time, hands the event to the verified core (`dertos-core`), and carries
//! out the decision: hand a message from the registers of one task to those
//! of another, or notifications to the registers of a task, let an
//! interrupt through again, give a task that is restarted the registers
//! that it started with, stop the system when the fault of a task means
//! that or when no task can run again, program the timer, tell the board
//! how deep the machine may sleep if no task runs, and hand back the
//! registers of the task to resume. It makes no decisions of its own.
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

use dertos_core::checksum::{NONE, TRAILER, with};
use dertos_core::config::{
    Access, Channel, Interrupt, Owner, Region, Signal, SleepState, TaskConfig, stack_holds,
    validate,
};
use dertos_core::kernel::{Effect, Event, SYS_SEND, consistent, step, syscall};
use dertos_core::task::{Stored, restore, store};
pub use dertos_core::task::{Task, TaskState};

/// Why the processor entered the kernel.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Trap {
    /// The running task made a system call.
    Syscall,
    /// The timer fired.
    Timer,
    /// A device raised an interrupt. Which one, [`Board::claim`] says.
    Interrupt,
    /// The running code faulted.
    Fault,
}

/// The registers of an interrupted task, as an architecture saves them in
/// kernel memory.
///
/// Six of them carry a system call and what comes back from it: its number
/// (see [`dertos_core::kernel`]), the task that it names, and four words of
/// message. "Sleep until" takes its time from the first two words of the
/// message, low half first; "notify" takes the notifications to set from
/// the first, and "enable" the interrupt line. A task that continues after a message was handed to it finds
/// [`OK`], the task that the message is from, and the message. One that
/// notifications were handed to finds [`NOTIFIED`], and the notifications
/// in the first word of the message. A call that hands nothing to its
/// caller leaves the six words as they were, so the first of them is then
/// not [`OK`].
pub trait Registers: Copy {
    /// The six words.
    fn words(&self) -> [u32; 6];
    /// Replaces the six words.
    fn set_words(&mut self, words: [u32; 6]);
}

/// What a task finds in the first of the six words of [`Registers`] when a
/// message was handed to it: the message that it waited for, or the answer
/// to the one that it sent.
pub const OK: u32 = 0;

/// What a task finds there when notifications were handed to it instead.
pub const NOTIFIED: u32 = 1;

// A task that sent a message and got no answer finds the number of its call
// there instead.
const _: () = assert!(SYS_SEND != OK);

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
    /// No task can run again: none is runnable, none waits for a time, and
    /// none for a message that an interrupt of its own can bring.
    NothingToRun,
    /// Code outside any task faulted: a failure of the kernel itself.
    KernelFault,
    /// The configuration does not keep tasks apart, or gives a task a stack
    /// it cannot start on. No task has run.
    BadConfig,
    /// The code of the kernel or of a task is not what was built: its
    /// checksum does not fit. No task has run.
    BadImage,
    /// The kernel's state is not one that the kernel can have left: its
    /// memory has changed by a fault of the hardware, or by an attack on it.
    StateCorrupt,
    /// A task has faulted whose fault means the safe state of the system.
    TaskFault,
}

/// Prepares a task for a run from its start: given the regions of the
/// system, the task's index and its stack region, returns the registers to
/// start the task with, or `None` if the region cannot hold a stack. The
/// kernel calls it only for a configuration that is valid, in which the
/// region is private, writable memory of that task, and only while the
/// task does not run: before its first run, and when it is restarted.
pub type Start<C> = fn(&[Region], usize, Region) -> Option<C>;

/// The registers with which task `tid` starts.
fn started<C>(config: &[TaskConfig], regions: &[Region], start: Start<C>, tid: usize) -> Option<C> {
    let stack = regions.get(config.get(tid)?.stack)?;
    start(regions, tid, *stack)
}

/// Whether the code region `code` holds an image and its trailer: the last
/// two words of the region are the number of bytes of the image, which
/// starts where the region starts, and the checksum of those bytes
/// (ADR 0022). An image has at least one byte, so a region that holds only
/// zeros holds none.
// IMPLEMENTS: REQ-IMG-004
fn intact(board: &impl Board, code: &Region) -> bool {
    let byte = |offset: u32| board.read(code.base.wrapping_add(offset));
    let word = |offset: u32| u32::from_le_bytes([0, 1, 2, 3].map(|i| byte(offset.wrapping_add(i))));
    let Some(room) = code.size.checked_sub(TRAILER) else {
        return false;
    };
    let (length, sum) = (word(room), word(room.wrapping_add(4)));
    // Whatever the length says, nothing outside the region is read.
    let image = (0..length.min(room)).fold(NONE, |sum, offset| with(sum, byte(offset)));
    0 < length && length <= room && image == sum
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

    /// The interrupt line that caused the [`Trap::Interrupt`] at hand, or
    /// `None` if there is none any more. From now on the line is held back:
    /// it causes no trap until [`Board::enable`] is called for it.
    fn claim(&mut self) -> Option<u32>;

    /// Lets the interrupt `line` cause a trap when its device next raises
    /// it, or at once if the device raises it now.
    fn enable(&mut self, line: u32);

    /// The byte at `address`. The kernel calls it only for addresses in the
    /// code regions of a configuration that is valid, and only before the
    /// first task runs.
    fn read(&self, address: u32) -> u8;

    /// Called when the running task changes; `run` is `None` when the kernel
    /// starts to idle. For tracing. Does nothing by default.
    fn switched(&mut self, _now: u64, _run: Option<usize>) {}

    /// Called at the end of every entry after which no task runs. The
    /// processor then waits for the next trap, and the machine may sleep
    /// meanwhile: as deep as its sleep state of number `depth`, and no
    /// deeper. 0 is no sleep state, only the wait. The timer is set early
    /// enough for the processor to be awake in time if waking takes no
    /// longer than the sleep table says. Does nothing by default: then the
    /// processor only waits.
    fn idle(&mut self, _depth: usize) {}

    /// Called when the system cannot continue. A product enters its safe
    /// state here.
    fn halt(&mut self, reason: Halt) -> !;
}

/// The tables that describe a system of `N` tasks, as the generator makes
/// them from its description (ADR 0011).
#[derive(Clone, Copy)]
pub struct Tables<'a, const N: usize> {
    /// The tasks.
    pub tasks: &'a [TaskConfig; N],
    /// The memory of the kernel and of each task.
    pub regions: &'a [Region],
    /// Who may send messages to whom.
    pub channels: &'a [Channel],
    /// Who may notify whom, and with what.
    pub signals: &'a [Signal],
    /// Which interrupt belongs to which task.
    pub interrupts: &'a [Interrupt],
    /// The sleep states of the machine, from the lightest.
    pub sleeps: &'a [SleepState],
}

/// The kernel: the configuration, the state of each task, the saved
/// registers of each task (a `C`, which the architecture defines), and the
/// board it runs on.
pub struct Kernel<'a, B: Board, C: Registers, const N: usize> {
    board: B,
    tables: Tables<'a, N>,
    start: Start<C>,
    /// The state of each task, in the form that can be examined.
    states: [Stored; N],
    /// The notifications of each task that it has not taken yet.
    pending: [u32; N],
    /// What each task has left of its budget, and until when.
    accounts: [(u64, u64); N],
    contexts: [C; N],
    /// The task that runs, or [`IDLE`].
    current: usize,
    /// When the kernel was last entered.
    last: u64,
}

impl<'a, B: Board, C: Registers, const N: usize> Kernel<'a, B, C, N> {
    /// Creates the kernel of the system that `tables` describe, or halts
    /// if the validator does not accept them, or if a region that can be
    /// executed does not hold an intact image: the code of the kernel and
    /// that of every task. Every interrupt of the table is let through
    /// from now on. Halts as well if `start` cannot prepare a task.
    // IMPLEMENTS: REQ-CFG-004
    // IMPLEMENTS: REQ-IMG-004
    // IMPLEMENTS: REQ-IRQ-003
    pub fn boot(mut board: B, tables: Tables<'a, N>, start: Start<C>) -> Self {
        let Tables { tasks, regions, .. } = tables;
        if !validate(tasks, regions, tables.channels) {
            board.halt(Halt::BadConfig);
        }
        let code = |region: &&Region| matches!(region.access, Access::ReadExecute);
        if !regions.iter().filter(code).all(|code| intact(&board, code)) {
            board.halt(Halt::BadImage);
        }
        let contexts = core::array::from_fn(|tid| match started(tasks, regions, start, tid) {
            Some(context) => context,
            None => board.halt(Halt::BadConfig),
        });
        for interrupt in tables.interrupts {
            board.enable(interrupt.line);
        }
        Self {
            board,
            tables,
            start,
            // Every task is due at time zero and none runs: a state that
            // the check at the first entry accepts, and that the first
            // entry turns into every task being runnable.
            states: [store(TaskState::Sleeping(0)); N],
            pending: [0; N],
            // No period has begun: each begins when its task first runs.
            accounts: [(0, 0); N],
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
        let mut tasks = self.tables.tasks.map(|task| Task {
            priority: task.priority,
            on_fault: task.on_fault,
            depth: task.depth,
            budget: task.budget,
            left: 0,
            until: 0,
            state: TaskState::Faulted,
            pending: 0,
        });
        let kept = self.states.iter().zip(self.pending).zip(self.accounts);
        for (task, ((stored, pending), (left, until))) in tasks.iter_mut().zip(kept) {
            match restore(*stored) {
                Some(state) => task.state = state,
                None => self.board.halt(Halt::StateCorrupt),
            }
            (task.pending, task.left, task.until) = (pending, left, until);
        }
        let current = (self.current != IDLE).then_some(self.current);
        if !consistent(&tasks, self.tables.channels, current, self.last) {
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
    // IMPLEMENTS: REQ-IPC-005
    // IMPLEMENTS: REQ-NTF-004
    // IMPLEMENTS: REQ-IRQ-003
    // IMPLEMENTS: REQ-SUP-003
    // IMPLEMENTS: REQ-SLP-004
    // IMPLEMENTS: REQ-BUD-005
    pub fn enter(&mut self, trap: Trap, context: &mut C, stack: Range<u64>) -> Option<usize> {
        let Tables {
            tasks: config,
            regions,
            ..
        } = self.tables;
        let now = self.board.now();
        let (mut tasks, current) = self.resume();
        if let Some(saved) = current.and_then(|tid| self.contexts.get_mut(tid)) {
            *saved = *context;
        }
        let event = match (current, trap) {
            (Some(tid), _) if !stack_holds(config, regions, tid, stack.start, stack.end) => {
                Event::Fault { tid }
            }
            (Some(tid), Trap::Syscall) => {
                let [number, partner, low, high, ..] = context.words();
                // A number too large for an index names no task.
                let partner = usize::try_from(partner).unwrap_or(usize::MAX);
                syscall(
                    tid,
                    number,
                    partner,
                    low,
                    u64::from(high) << 32 | u64::from(low),
                )
            }
            (Some(tid), Trap::Fault) => Event::Fault { tid },
            (None, Trap::Fault) => self.board.halt(Halt::KernelFault),
            (_, Trap::Timer) | (None, Trap::Syscall) => Event::Timer,
            // An interrupt that is not claimed, here or because the task
            // that it interrupted has just been stopped above, comes again.
            (_, Trap::Interrupt) => match self.board.claim() {
                Some(line) => Event::Interrupt { line },
                None => Event::Timer,
            },
        };

        let decision = step(
            &mut tasks,
            self.tables.channels,
            self.tables.signals,
            self.tables.interrupts,
            self.tables.sleeps,
            event,
            self.last,
            now,
        );
        self.states = tasks.map(|task| store(task.state));
        self.pending = tasks.map(|task| task.pending);
        self.accounts = tasks.map(|task| (task.left, task.until));
        self.last = now;
        self.current = decision.run.unwrap_or(IDLE);
        self.perform(decision.effect);

        let Some(depth) = decision.sleep else {
            self.board.halt(Halt::NothingToRun);
        };
        self.board.set_alarm(decision.wake_at);
        if decision.run != current {
            self.board.switched(now, decision.run);
        }
        if decision.run.is_none() {
            self.board.idle(depth);
        }
        let next = decision.run.and_then(|tid| self.contexts.get(tid))?;
        *context = *next;
        decision.run
    }

    // IMPLEMENTS: REQ-IPC-005
    // IMPLEMENTS: REQ-IPC-007
    // IMPLEMENTS: REQ-NTF-004
    // IMPLEMENTS: REQ-IRQ-003
    // IMPLEMENTS: REQ-SUP-003
    /// Does what else the core has decided. The four words of a message go
    /// from the registers of the one task to those of the other, which also
    /// finds there that a message has come, and from whom. Notifications go
    /// into the registers of the task that gets them, which also finds
    /// there that they are notifications. An interrupt is let through
    /// again. A task that is restarted gets the registers that it started
    /// with. The system stops when the fault of a task means that. Nothing
    /// else changes a register of a task: one whose wait for a message has
    /// ended at its time finds them as they were.
    fn perform(&mut self, effect: Effect) {
        let (to, words) = match effect {
            Effect::Nothing => return,
            Effect::Enable { line } => return self.board.enable(line),
            Effect::Halt => self.board.halt(Halt::TaskFault),
            Effect::Restart { task } => {
                let fresh = started(self.tables.tasks, self.tables.regions, self.start, task);
                match (self.contexts.get_mut(task), fresh) {
                    (Some(context), Some(fresh)) => *context = fresh,
                    // The task started on this stack before, so the
                    // configuration is not what it was then.
                    _ => self.board.halt(Halt::StateCorrupt),
                }
                return;
            }
            Effect::Message { from, to } => {
                let (Some(sender), Ok(name)) = (self.contexts.get(from), u32::try_from(from))
                else {
                    return;
                };
                let [_, _, first, second, third, fourth] = sender.words();
                (to, [OK, name, first, second, third, fourth])
            }
            Effect::Notification { to, bits } => (to, [NOTIFIED, 0, bits, 0, 0, 0]),
        };
        if let Some(receiver) = self.contexts.get_mut(to) {
            receiver.set_words(words);
        }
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
    use dertos_core::config::{Budget, OnFault};
    use dertos_core::kernel::{
        SYS_ENABLE, SYS_NOTIFY, SYS_RECEIVE, SYS_RECEIVE_UNTIL, SYS_REPLY, SYS_RESTART,
        SYS_SLEEP_UNTIL,
    };
    use std::cell::Cell;
    use std::panic::{AssertUnwindSafe, catch_unwind};
    use std::string::String;
    use std::vec::Vec;

    /// A board with a hand-set clock that records what the kernel asks of it.
    #[derive(Default)]
    struct TestBoard {
        now: u64,
        alarm: Option<u64>,
        switches: Vec<(u64, Option<usize>)>,
        /// The interrupt line that a device raises, if one does.
        raised: Option<u32>,
        /// The interrupt lines that are let through, in the order in which
        /// the kernel let them.
        enabled: Vec<u32>,
        /// How deep the kernel let the machine sleep, each time that it
        /// did.
        idles: Vec<usize>,
        /// What the memory from the address `FLASH` holds. Zero after it.
        flash: Vec<u8>,
    }

    /// Where the memory for code begins in these tests.
    const FLASH: u32 = 0x8000;

    impl Board for &mut TestBoard {
        fn now(&mut self) -> u64 {
            self.now
        }
        fn set_alarm(&mut self, wake_at: Option<u64>) {
            self.alarm = wake_at;
        }
        fn claim(&mut self) -> Option<u32> {
            let line = self.raised.take()?;
            self.enabled.retain(|enabled| *enabled != line);
            Some(line)
        }
        fn enable(&mut self, line: u32) {
            self.enabled.push(line);
        }
        fn read(&self, address: u32) -> u8 {
            let at = usize::try_from(address - FLASH).expect("an address fits");
            self.flash.get(at).copied().unwrap_or(0)
        }
        fn switched(&mut self, now: u64, run: Option<usize>) {
            self.switches.push((now, run));
        }
        fn idle(&mut self, depth: usize) {
            self.idles.push(depth);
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
            on_fault: OnFault::Stop,
            depth: 2,
            budget: None,
        }
    }

    /// The tables of a system of two tasks that has nothing but tasks and
    /// their stacks.
    const fn tables<'a>(tasks: &'a [TaskConfig; 2], regions: &'a [Region]) -> Tables<'a, 2> {
        Tables {
            tasks,
            regions,
            channels: &[],
            signals: &[],
            interrupts: &[],
            sleeps: &[],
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
        words: [u32; 6],
    }

    impl Registers for Context {
        fn words(&self) -> [u32; 6] {
            self.words
        }
        fn set_words(&mut self, words: [u32; 6]) {
            self.words = words;
        }
    }

    const fn at(stack_pointer: u64) -> Context {
        Context {
            stack_pointer,
            words: [0; 6],
        }
    }

    /// The words of the call "sleep until `wake_at`": the time is in the
    /// first two words of the message, low half first.
    const fn sleep_until(wake_at: u64) -> [u32; 6] {
        [
            SYS_SLEEP_UNTIL,
            0,
            wake_at as u32,
            (wake_at >> 32) as u32,
            0,
            0,
        ]
    }

    type TestKernel<'a> = Kernel<'a, &'a mut TestBoard, Context, 2>;

    /// A kernel for `TASKS`, each starting at the top of its stack.
    fn boot(board: &mut TestBoard) -> TestKernel<'_> {
        Kernel::boot(board, tables(&TASKS, &REGIONS), |_, _, stack| {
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
            words: sleep_until(wake_at),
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
            words: sleep_until(50),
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
            words: [99, 0, 0, 0, 0, 0],
        };
        assert_eq!(enter(&mut kernel, Trap::Syscall, unknown), Some(0x300));
        assert_eq!(sleep(&mut kernel, 0x2E0, 80), None);
    }

    // TESTS: REQ-SHL-001
    #[test]
    fn the_time_of_a_call_is_two_words_low_half_first() {
        let mut board = TestBoard::default();
        let mut kernel = boot(&mut board);
        enter(&mut kernel, Trap::Timer, at(0));
        sleep(&mut kernel, 0x1F0, 0x0000_0002_0000_0001);
        assert_eq!(sleep(&mut kernel, 0x2E0, u64::MAX), None);
        assert_eq!(kernel.board.alarm, Some(0x0000_0002_0000_0001));
    }

    /// Task 1 may send to task 0, which is the more urgent.
    const CHANNELS: [Channel; 1] = [Channel { from: 1, to: 0 }];

    /// Task 1 may set two notifications for task 0.
    const SIGNALS: [Signal; 1] = [Signal {
        from: 1,
        to: 0,
        bits: 0b110,
    }];

    /// Interrupt 5 belongs to task 0 and interrupt 3 to task 1.
    const INTERRUPTS: [Interrupt; 2] = [
        Interrupt {
            line: 5,
            owner: 0,
            bits: 0b1000,
        },
        Interrupt {
            line: 3,
            owner: 1,
            bits: 0b1,
        },
    ];

    /// Waking takes 3 ticks from the first sleep state of the machine and
    /// 20 from the second.
    const SLEEPS: [SleepState; 2] = [SleepState { wake: 3 }, SleepState { wake: 20 }];

    /// A kernel with that channel, that signal, those interrupts and those
    /// sleep states, in which task 0 runs first.
    fn messages(board: &mut TestBoard) -> TestKernel<'_> {
        let tables = Tables {
            channels: &CHANNELS,
            signals: &SIGNALS,
            interrupts: &INTERRUPTS,
            sleeps: &SLEEPS,
            ..tables(&TASKS, &REGIONS)
        };
        let mut kernel: TestKernel =
            Kernel::boot(board, tables, |_, _, stack| Some(at(u64::from(stack.base))));
        enter(&mut kernel, Trap::Timer, at(0));
        kernel
    }

    /// The registers of task 0 when it traps with these words of a call.
    fn server(words: [u32; 6]) -> Context {
        Context {
            stack_pointer: 0x100,
            words,
        }
    }

    /// The registers of task 1 when it traps with these words of a call.
    fn client(words: [u32; 6]) -> Context {
        Context {
            stack_pointer: 0x200,
            words,
        }
    }

    /// Enters the kernel with a system call. Returns the task that resumes
    /// and its registers.
    fn call(kernel: &mut TestKernel, context: Context) -> (Option<usize>, Context) {
        let mut context = context;
        let stack = context.stack_pointer..context.stack_pointer + 8;
        (kernel.enter(Trap::Syscall, &mut context, stack), context)
    }

    // TESTS: REQ-IPC-005
    // TESTS: REQ-IPC-001
    // TESTS: REQ-IPC-002
    #[test]
    fn a_message_and_its_answer_travel_between_the_registers_that_the_kernel_keeps() {
        let mut board = TestBoard::default();
        let mut kernel = messages(&mut board);
        let receive = server([SYS_RECEIVE, 9, 9, 9, 9, 9]);

        // The server waits for a message; the client runs and sends one.
        assert_eq!(call(&mut kernel, receive).0, Some(1));
        let request = client([SYS_SEND, 0, 11, 22, 33, 44]);
        // The server continues: a message has come, from task 1, and this
        // is it. Its stack pointer is its own.
        let (resumes, context) = call(&mut kernel, request);
        assert_eq!(
            (resumes, context),
            (Some(0), server([OK, 1, 11, 22, 33, 44]))
        );

        // It answers and keeps running, with its registers as they were.
        let answer = server([SYS_REPLY, 1, 55, 66, 77, 88]);
        assert_eq!(call(&mut kernel, answer), (Some(0), answer));
        // When it waits again, the client continues with the answer.
        let (resumes, context) = call(&mut kernel, receive);
        assert_eq!(
            (resumes, context),
            (Some(1), client([OK, 0, 55, 66, 77, 88]))
        );
    }

    // TESTS: REQ-IPC-005
    // TESTS: REQ-IPC-001
    #[test]
    fn a_message_waits_in_the_registers_of_its_sender_until_it_is_taken() {
        let mut board = TestBoard::default();
        let mut kernel = messages(&mut board);
        let asleep = Context {
            words: sleep_until(50),
            ..server([0; 6])
        };
        assert_eq!(call(&mut kernel, asleep).0, Some(1));
        // The receiver sleeps: the sender waits, and nothing runs.
        let request = client([SYS_SEND, 0, 11, 22, 33, 44]);
        assert_eq!(call(&mut kernel, request).0, None);

        kernel.board.now = 50;
        assert_eq!(enter(&mut kernel, Trap::Timer, at(0)), Some(0x100));
        let (resumes, context) = call(&mut kernel, server([SYS_RECEIVE, 0, 0, 0, 0, 0]));
        assert_eq!(
            (resumes, context),
            (Some(0), server([OK, 1, 11, 22, 33, 44]))
        );
    }

    // TESTS: REQ-IPC-005
    // TESTS: REQ-IPC-003
    #[test]
    fn a_task_whose_message_failed_finds_its_registers_as_they_were() {
        let mut board = TestBoard::default();
        let mut kernel = messages(&mut board);
        // The receiver faults, before the message and after it.
        assert_eq!(enter(&mut kernel, Trap::Fault, at(0x100)), Some(0x200));
        let request = client([SYS_SEND, 0, 11, 22, 33, 44]);
        assert_eq!(call(&mut kernel, request), (Some(1), request));
        assert_ne!(request.words[0], OK);

        let mut board = TestBoard::default();
        let mut kernel = messages(&mut board);
        call(&mut kernel, server([SYS_RECEIVE, 0, 0, 0, 0, 0]));
        call(&mut kernel, request);
        let (resumes, context) = call(&mut kernel, server([99, 0, 0, 0, 0, 0]));
        assert_eq!(
            (resumes, context),
            (Some(1), client([SYS_SEND, 0, 11, 22, 33, 44]))
        );
    }

    /// The words of the call "wait for a message until `until`": the time
    /// is where "sleep until" has it.
    const fn receive_until(until: u64) -> [u32; 6] {
        [
            SYS_RECEIVE_UNTIL,
            0,
            until as u32,
            (until >> 32) as u32,
            0,
            0,
        ]
    }

    // TESTS: REQ-IPC-007
    // TESTS: REQ-IPC-006
    #[test]
    fn a_wait_that_ends_at_its_time_leaves_the_registers_as_they_were() {
        let mut board = TestBoard::default();
        let mut kernel = messages(&mut board);
        let waits = server(receive_until(50));
        assert_eq!(call(&mut kernel, waits).0, Some(1));
        // Nothing runs until time 50: the client sleeps for longer. Waking
        // takes 20 ticks.
        assert_eq!(sleep(&mut kernel, 0x200, 80), None);
        assert_eq!(kernel.board.alarm, Some(30));

        kernel.board.now = 50;
        let mut context = at(0);
        let resumes = kernel.enter(Trap::Timer, &mut context, 0..8);
        assert_eq!((resumes, context), (Some(0), waits));
        // Neither a message nor notifications have come.
        assert!(![OK, NOTIFIED].contains(&context.words[0]));
    }

    // TESTS: REQ-IPC-007
    // TESTS: REQ-IPC-006
    #[test]
    fn a_message_and_notifications_reach_a_task_that_waits_until_a_time() {
        // The time is all 64 bits: this one is far off.
        let waits = server(receive_until(1 << 32));
        let mut board = TestBoard::default();
        let mut kernel = messages(&mut board);
        assert_eq!(call(&mut kernel, waits).0, Some(1));
        kernel.board.now = 50;
        let (resumes, context) = call(&mut kernel, client([SYS_SEND, 0, 11, 22, 33, 44]));
        assert_eq!(
            (resumes, context),
            (Some(0), server([OK, 1, 11, 22, 33, 44]))
        );

        let mut board = TestBoard::default();
        let mut kernel = messages(&mut board);
        assert_eq!(call(&mut kernel, waits).0, Some(1));
        kernel.board.now = 50;
        let (resumes, context) = call(&mut kernel, client([SYS_NOTIFY, 0, 0b10, 0, 0, 0]));
        assert_eq!(
            (resumes, context),
            (Some(0), server([NOTIFIED, 0, 0b10, 0, 0, 0]))
        );
    }

    // TESTS: REQ-IPC-001
    #[test]
    fn a_task_that_sends_where_it_has_no_channel_is_stopped() {
        // To the less urgent task, and to numbers that name no task.
        for to in [1, 2, u32::MAX] {
            let mut board = TestBoard::default();
            let mut kernel = messages(&mut board);
            let (resumes, _) = call(&mut kernel, server([SYS_SEND, to, 0, 0, 0, 0]));
            assert_eq!(resumes, Some(1));
            // Nothing runs until time 80, and waking takes 20 ticks.
            assert_eq!(sleep(&mut kernel, 0x200, 80), None);
            assert_eq!(kernel.board.alarm, Some(60));
        }
    }

    // TESTS: REQ-NTF-004
    // TESTS: REQ-NTF-001
    #[test]
    fn notifications_reach_the_registers_of_a_task_that_waits_for_a_message() {
        let mut board = TestBoard::default();
        let mut kernel = messages(&mut board);
        assert_eq!(
            call(&mut kernel, server([SYS_RECEIVE, 9, 9, 9, 9, 9])).0,
            Some(1)
        );
        // The server continues: notifications have come, and these are
        // they. Nothing else is left of what was in the six words.
        let (resumes, context) = call(&mut kernel, client([SYS_NOTIFY, 0, 0b100, 7, 7, 7]));
        assert_eq!(
            (resumes, context),
            (Some(0), server([NOTIFIED, 0, 0b100, 0, 0, 0]))
        );
    }

    // TESTS: REQ-NTF-004
    // TESTS: REQ-NTF-001
    // TESTS: REQ-NTF-002
    #[test]
    fn notifications_are_kept_by_the_kernel_until_the_task_asks_for_a_message() {
        let mut board = TestBoard::default();
        let mut kernel = messages(&mut board);
        let asleep = Context {
            words: sleep_until(50),
            ..server([0; 6])
        };
        assert_eq!(call(&mut kernel, asleep).0, Some(1));
        // The one who notifies keeps running, with its registers as they
        // were, and the task that sleeps is left asleep.
        for bits in [0b010, 0b100, 0b010] {
            let notify = client([SYS_NOTIFY, 0, bits, 0, 0, 0]);
            assert_eq!(call(&mut kernel, notify), (Some(1), notify));
        }
        assert_eq!(kernel.board.alarm, Some(50));

        kernel.board.now = 50;
        assert_eq!(enter(&mut kernel, Trap::Timer, at(0x200)), Some(0x100));
        // All of them come at once, and before a message would.
        let receive = server([SYS_RECEIVE, 9, 9, 9, 9, 9]);
        assert_eq!(
            call(&mut kernel, receive),
            (Some(0), server([NOTIFIED, 0, 0b110, 0, 0, 0]))
        );
        // After that there is none left: the task waits.
        assert_eq!(call(&mut kernel, receive).0, Some(1));
    }

    // TESTS: REQ-NTF-001
    #[test]
    fn a_task_that_notifies_as_no_signal_lets_it_is_stopped() {
        // A notification that the signal does not include, none at all, a
        // task that it has no signal to, and a number that names no task.
        for (to, bits) in [
            (0, 0b001),
            (0, 0b111),
            (0, 0),
            (1, 0b010),
            (u32::MAX, 0b010),
        ] {
            let mut board = TestBoard::default();
            let mut kernel = messages(&mut board);
            assert_eq!(sleep(&mut kernel, 0x100, 80), Some(0x200));
            let (resumes, _) = call(&mut kernel, client([SYS_NOTIFY, to, bits, 0, 0, 0]));
            assert_eq!(resumes, None);
            // The task that it meant to notify has no notification.
            assert_eq!(kernel.pending, [0, 0]);
        }
    }

    /// Enters the kernel because a device raises interrupt `line`, while
    /// the task with this stack pointer runs. Returns the task that
    /// resumes and its registers.
    fn raise(kernel: &mut TestKernel, line: u32, stack_pointer: u64) -> (Option<usize>, Context) {
        kernel.board.raised = Some(line);
        let mut context = Context {
            stack_pointer,
            words: [7; 6],
        };
        let stack = stack_pointer..stack_pointer + 8;
        (kernel.enter(Trap::Interrupt, &mut context, stack), context)
    }

    // TESTS: REQ-IRQ-003
    // TESTS: REQ-IRQ-001
    #[test]
    fn an_interrupt_is_held_back_and_its_task_notified() {
        let mut board = TestBoard::default();
        let mut kernel = messages(&mut board);
        // Every interrupt of the table is let through from the start.
        assert_eq!(kernel.board.enabled, [5, 3]);
        assert_eq!(
            call(&mut kernel, server([SYS_RECEIVE, 9, 9, 9, 9, 9])).0,
            Some(1)
        );

        // The task that waits for a message gets the notification of its
        // interrupt at once, in its registers, and runs.
        let (resumes, context) = raise(&mut kernel, 5, 0x200);
        assert_eq!(
            (resumes, context),
            (Some(0), server([NOTIFIED, 0, 0b1000, 0, 0, 0]))
        );
        assert_eq!(kernel.board.enabled, [3]);

        // The task that runs keeps running, with its registers as they
        // were, and finds the notification when it asks for a message.
        let (resumes, context) = raise(&mut kernel, 3, 0x100);
        assert_eq!((resumes, context.words), (Some(0), [7; 6]));
        assert!(kernel.board.enabled.is_empty());
        assert_eq!(
            call(&mut kernel, server([SYS_RECEIVE, 9, 9, 9, 9, 9])).0,
            Some(1)
        );
        assert_eq!(
            call(&mut kernel, client([SYS_RECEIVE, 9, 9, 9, 9, 9])),
            (Some(1), client([NOTIFIED, 0, 0b1, 0, 0, 0]))
        );
    }

    // TESTS: REQ-IRQ-003
    // TESTS: REQ-IRQ-002
    #[test]
    fn a_task_lets_its_interrupt_through_again_and_no_other() {
        let mut board = TestBoard::default();
        let mut kernel = messages(&mut board);
        raise(&mut kernel, 5, 0x100);
        raise(&mut kernel, 3, 0x100);
        assert!(kernel.board.enabled.is_empty());

        // Its own: it keeps running, with its registers as they were.
        let enable = server([SYS_ENABLE, 9, 5, 9, 9, 9]);
        assert_eq!(call(&mut kernel, enable), (Some(0), enable));
        assert_eq!(kernel.board.enabled, [5]);
        // That of another task, or one that no task has: it is stopped,
        // and nothing is let through.
        for line in [3, 4] {
            let mut board = TestBoard::default();
            let mut kernel = messages(&mut board);
            raise(&mut kernel, 3, 0x100);
            let (resumes, _) = call(&mut kernel, server([SYS_ENABLE, 9, line, 9, 9, 9]));
            assert_eq!(resumes, Some(1));
            assert_eq!(kernel.board.enabled, [5]);
        }
    }

    // TESTS: REQ-IRQ-003
    #[test]
    fn an_interrupt_while_nothing_runs_wakes_its_task() {
        let mut board = TestBoard::default();
        let mut kernel = messages(&mut board);
        assert_eq!(
            call(&mut kernel, server([SYS_RECEIVE, 9, 9, 9, 9, 9])).0,
            Some(1)
        );
        assert_eq!(sleep(&mut kernel, 0x200, 90), None);
        kernel.board.raised = Some(5);
        assert_eq!(enter(&mut kernel, Trap::Interrupt, at(0)), Some(0x100));
        // A trap for an interrupt that is not there any more changes
        // nothing.
        let (resumes, context) = {
            let mut context = server([7; 6]);
            let resumes = kernel.enter(Trap::Interrupt, &mut context, 0x100..0x108);
            (resumes, context)
        };
        assert_eq!((resumes, context), (Some(0), server([7; 6])));
    }

    // TESTS: REQ-BUD-005
    #[test]
    fn a_task_is_charged_from_entry_to_entry_and_stopped_when_its_budget_is_used_up() {
        // The less urgent task may run for 30 ticks in every 100.
        let budget = Some(Budget {
            ticks: 30,
            period: 100,
        });
        let tasks = [TASKS[0], TaskConfig { budget, ..TASKS[1] }];
        let mut board = TestBoard::default();
        let mut kernel: TestKernel =
            Kernel::boot(&mut board, tables(&tasks, &REGIONS), |_, _, s| {
                Some(at(u64::from(s.base) + u64::from(s.size)))
            });
        assert_eq!(enter(&mut kernel, Trap::Timer, at(0)), Some(0x200));
        // It begins to run at 200: the timer is set for the end of its
        // budget, not for when the other task wakes.
        kernel.board.now = 200;
        assert_eq!(sleep(&mut kernel, 0x1F0, 1000), Some(0x300));
        assert_eq!(kernel.board.alarm, Some(230));
        // An entry at 210 for something else: what is left is kept from
        // entry to entry, and the timer stays where it was.
        kernel.board.now = 210;
        assert_eq!(enter(&mut kernel, Trap::Interrupt, at(0x2F0)), Some(0x2F0));
        assert_eq!(kernel.board.alarm, Some(230));
        // It still runs at 230: it is stopped, and nothing runs until the
        // other task wakes.
        kernel.board.now = 230;
        assert_eq!(enter(&mut kernel, Trap::Timer, at(0x2E0)), None);
        assert_eq!(kernel.board.alarm, Some(1000));
        kernel.board.now = 1000;
        assert_eq!(enter(&mut kernel, Trap::Timer, at(0)), Some(0x1F0));
        assert_eq!(sleep(&mut kernel, 0x1F0, 2000), None);
    }

    // TESTS: REQ-SLP-004
    #[test]
    fn the_board_is_told_how_deep_the_machine_may_sleep_whenever_no_task_runs() {
        let mut board = TestBoard::default();
        let mut kernel = messages(&mut board);
        // While a task runs the board is told nothing.
        assert_eq!(sleep(&mut kernel, 0x100, 100), Some(0x200));
        assert_eq!(kernel.board.idles, []);
        // Nothing runs until time 100. Waking from the second sleep state
        // takes 20 ticks, so the timer is set that much earlier.
        assert_eq!(sleep(&mut kernel, 0x200, 100), None);
        assert_eq!(
            (kernel.board.idles.as_slice(), kernel.board.alarm),
            (&[2][..], Some(80))
        );
        // Then 20 ticks are left, which is not more than waking takes: the
        // first sleep state, and then none.
        for (now, depth, alarm) in [(80, 1, 97), (97, 0, 100)] {
            kernel.board.now = now;
            assert_eq!(enter(&mut kernel, Trap::Timer, at(0)), None);
            assert_eq!(kernel.board.idles.last(), Some(&depth));
            assert_eq!(kernel.board.alarm, Some(alarm));
        }
        kernel.board.now = 100;
        assert_eq!(enter(&mut kernel, Trap::Timer, at(0)), Some(0x100));
        assert_eq!(kernel.board.idles, [2, 1, 0]);
        assert_eq!(kernel.board.switches.last(), Some(&(100, Some(0))));
    }

    // TESTS: REQ-SLP-004
    // TESTS: REQ-IRQ-003
    #[test]
    fn the_kernel_waits_without_a_timer_while_only_a_device_can_make_a_task_run() {
        let mut board = TestBoard::default();
        let mut kernel = messages(&mut board);
        // Task 0 waits for a message, and has interrupt 5. Task 1 stops.
        assert_eq!(
            call(&mut kernel, server([SYS_RECEIVE, 9, 9, 9, 9, 9])).0,
            Some(1)
        );
        assert_eq!(call(&mut kernel, client([u32::MAX, 0, 0, 0, 0, 0])).0, None);
        assert_eq!(
            (kernel.board.idles.as_slice(), kernel.board.alarm),
            (&[2][..], None)
        );
        // However long it takes: the interrupt makes task 0 run.
        kernel.board.now = 1_000_000;
        let (resumes, context) = raise(&mut kernel, 5, 0);
        assert_eq!(
            (resumes, context),
            (Some(0), server([NOTIFIED, 0, 0b1000, 0, 0, 0]))
        );
    }

    // TESTS: REQ-SLP-004
    #[test]
    #[should_panic(expected = "halt: NothingToRun")]
    fn halts_when_the_only_task_that_waits_has_no_interrupt() {
        let mut board = TestBoard::default();
        let mut kernel = boot(&mut board);
        enter(&mut kernel, Trap::Timer, at(0));
        // Task 0 waits for a message that nothing can bring it once task 1
        // has stopped.
        let mut receive = Context {
            stack_pointer: 0x1F0,
            words: [SYS_RECEIVE, 0, 0, 0, 0, 0],
        };
        kernel.enter(Trap::Syscall, &mut receive, 0x1F0..0x1F8);
        enter(&mut kernel, Trap::Fault, at(0x2F0));
    }

    // TESTS: REQ-IRQ-003
    // TESTS: REQ-CTX-002
    #[test]
    fn an_interrupt_that_finds_a_stray_stack_pointer_is_left_to_come_again() {
        let mut board = TestBoard::default();
        let mut kernel = messages(&mut board);
        // The task that runs is stopped, and the interrupt is not taken.
        let (resumes, _) = raise(&mut kernel, 3, 0x300);
        assert_eq!(resumes, Some(1));
        assert_eq!(kernel.board.raised, Some(3));
        assert_eq!(kernel.board.enabled, [5, 3]);
        // It comes again at once, and is taken.
        let (resumes, _) = raise(&mut kernel, 3, 0x200);
        assert_eq!(resumes, Some(1));
        assert_eq!(kernel.board.enabled, [5]);
        assert_eq!(kernel.pending, [0, 0b1]);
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
        let start: Start<Context> = |regions, tid, stack| {
            // The region is the one that the configuration names.
            assert_eq!((regions[tid].base, stack.size), (stack.base, 0x100));
            Some(at(u64::from(stack.base)))
        };
        let mut kernel: TestKernel = Kernel::boot(&mut board, tables(&TASKS, &REGIONS), start);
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
        let _: TestKernel = Kernel::boot(&mut board, tables(&TASKS, &regions), |_, _, _| {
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
        let tables = Tables {
            channels: &channels,
            ..tables(&TASKS, &REGIONS)
        };
        let _: TestKernel = Kernel::boot(&mut board, tables, |_, _, _| {
            unreachable!("no stack is touched before the configuration is known to be valid")
        });
    }

    // TESTS: REQ-CFG-004
    #[test]
    #[should_panic(expected = "halt: BadConfig")]
    fn halts_when_a_task_cannot_start_on_its_stack() {
        let mut board = TestBoard::default();
        let _: TestKernel = Kernel::boot(&mut board, tables(&TASKS, &REGIONS), |_, tid, _| {
            (tid == 0).then_some(at(0))
        });
    }

    /// The code region of task 0 in the tests of images: 32 bytes.
    const CODE: Region = Region {
        owner: Owner::Task(0),
        base: FLASH,
        size: 32,
        access: Access::ReadExecute,
        shared: false,
    };

    /// What `CODE` holds when the image is `image`: the image, nothing up
    /// to the trailer, and its length and checksum there.
    fn flash(image: &[u8]) -> Vec<u8> {
        let length = u32::try_from(image.len()).expect("an image is short");
        let mut flash = image.to_vec();
        flash.resize(24, 0);
        flash.extend(length.to_le_bytes());
        flash.extend(dertos_core::checksum::checksum(image).to_le_bytes());
        flash
    }

    fn holding(flash: Vec<u8>) -> TestBoard {
        TestBoard {
            flash,
            ..TestBoard::default()
        }
    }

    // TESTS: REQ-IMG-004
    #[test]
    fn an_image_with_its_length_and_checksum_is_intact() {
        assert!(intact(&&mut holding(flash(b"an image")), &CODE));
        // One that takes all the room there is.
        assert!(intact(&&mut holding(flash(&[0xA5; 24])), &CODE));
    }

    // TESTS: REQ-IMG-004
    #[test]
    fn a_changed_bit_anywhere_in_an_image_or_its_trailer_is_noticed() {
        let image = b"an image";
        for at in (0..image.len()).chain(24..32) {
            for bit in 0..8 {
                let mut changed = flash(image);
                changed[at] ^= 1 << bit;
                assert!(
                    !intact(&&mut holding(changed), &CODE),
                    "byte {at}, bit {bit}"
                );
            }
        }
    }

    // TESTS: REQ-IMG-004
    #[test]
    fn memory_that_holds_no_image_is_not_intact() {
        // Nothing was loaded: zeros, as in an emulator, or ones, as in
        // flash that was erased.
        assert!(!intact(&&mut holding([0; 32].to_vec()), &CODE));
        assert!(!intact(&&mut holding([0xFF; 32].to_vec()), &CODE));
        // A length that reaches into the trailer, with the checksum of
        // what is there.
        let mut long = flash(&[0; 24]);
        long[24..28].copy_from_slice(&25_u32.to_le_bytes());
        let sum = dertos_core::checksum::checksum(&long[..25]);
        long[28..].copy_from_slice(&sum.to_le_bytes());
        assert!(!intact(&&mut holding(long), &CODE));
        // A region with no room for a trailer.
        let small = Region { size: 7, ..CODE };
        assert!(!intact(&&mut holding(flash(b"an image")), &small));
    }

    // TESTS: REQ-IMG-004
    #[test]
    fn boots_when_the_image_of_every_code_region_is_intact() {
        let regions = [stack(0, 0x100), stack(1, 0x200), CODE];
        let mut board = holding(flash(b"an image"));
        let _: TestKernel = Kernel::boot(&mut board, tables(&TASKS, &regions), |_, _, stack| {
            Some(at(u64::from(stack.base)))
        });
    }

    // TESTS: REQ-IMG-004
    #[test]
    #[should_panic(expected = "halt: BadImage")]
    fn halts_before_a_task_is_prepared_when_an_image_has_changed() {
        let regions = [stack(0, 0x100), stack(1, 0x200), CODE];
        let mut changed = flash(b"an image");
        changed[3] ^= 0x10;
        let mut board = holding(changed);
        let _: TestKernel = Kernel::boot(&mut board, tables(&TASKS, &regions), |_, _, _| {
            unreachable!("no stack is touched before the images are known to be intact")
        });
    }

    /// Task 0 is the supervisor of task 1, and its own fault means the safe
    /// state.
    const SUPERVISED: [TaskConfig; 2] = [
        TaskConfig {
            on_fault: OnFault::Halt,
            ..task(0, 0)
        },
        TaskConfig {
            on_fault: OnFault::Report { to: 0, bits: 0b100 },
            ..task(1, 1)
        },
    ];

    std::thread_local! {
        /// Whether a task can be started.
        static STARTS: Cell<bool> = const { Cell::new(true) };
    }

    /// A kernel for `SUPERVISED`, in which task 0 waits for a message and
    /// task 1 runs. Each starts at the base of its stack.
    fn supervised(board: &mut TestBoard) -> TestKernel<'_> {
        STARTS.set(true);
        let start: Start<Context> = |_, _, stack| STARTS.get().then_some(at(u64::from(stack.base)));
        let mut kernel: TestKernel = Kernel::boot(board, tables(&SUPERVISED, &REGIONS), start);
        enter(&mut kernel, Trap::Timer, at(0));
        assert_eq!(
            call(&mut kernel, server([SYS_RECEIVE, 0, 0, 0, 0, 0])).0,
            Some(1)
        );
        kernel
    }

    // TESTS: REQ-SUP-003
    // TESTS: REQ-SUP-001
    // TESTS: REQ-SUP-002
    #[test]
    fn a_supervisor_is_told_of_a_fault_and_the_task_it_restarts_starts_anew() {
        let mut board = TestBoard::default();
        let mut kernel = supervised(&mut board);

        // Task 1 faults somewhere in its stack: its supervisor continues,
        // and finds the notification of the fault.
        let mut context = client([1, 2, 3, 4, 5, 6]);
        context.stack_pointer = 0x2C0;
        let resumes = kernel.enter(Trap::Fault, &mut context, 0x2C0..0x2C8);
        assert_eq!(
            (resumes, context),
            (Some(0), server([NOTIFIED, 0, 0b100, 0, 0, 0]))
        );

        // It restarts the task, and runs on with its registers as they were.
        let restart = server([SYS_RESTART, 1, 0, 0, 0, 0]);
        assert_eq!(call(&mut kernel, restart), (Some(0), restart));
        // When it waits again, the task runs with the registers that it
        // started with, not those that it faulted with.
        let (resumes, context) = call(&mut kernel, server([SYS_RECEIVE, 0, 0, 0, 0, 0]));
        assert_eq!((resumes, context), (Some(1), at(0x200)));
    }

    // TESTS: REQ-SUP-003
    #[test]
    #[should_panic(expected = "halt: TaskFault")]
    fn the_system_stops_when_the_fault_of_a_task_means_the_safe_state() {
        let mut board = TestBoard::default();
        let mut kernel = supervised(&mut board);
        enter(&mut kernel, Trap::Fault, client([0; 6]));
        // The supervisor runs, and faults itself.
        enter(&mut kernel, Trap::Fault, server([0; 6]));
    }

    // TESTS: REQ-SUP-003
    #[test]
    #[should_panic(expected = "halt: StateCorrupt")]
    fn halts_when_a_task_that_is_restarted_cannot_start_again() {
        let mut board = TestBoard::default();
        let mut kernel = supervised(&mut board);
        enter(&mut kernel, Trap::Fault, client([0; 6]));
        STARTS.set(false);
        call(&mut kernel, server([SYS_RESTART, 1, 0, 0, 0, 0]));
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

    // TESTS: REQ-KRN-003
    // TESTS: REQ-IPC-004
    #[test]
    fn a_task_that_waits_as_the_kernel_would_not_have_let_it_halts_the_system() {
        // A task that waits for no task names one.
        assert!(notices(false, |kernel| kernel.states[1].partner = 1));
        // A task waits for a task that it has no channel to.
        let waits = store(TaskState::Sending(1));
        assert!(notices(true, |kernel| kernel.states[0] = waits));
    }

    // TESTS: REQ-KRN-003
    // TESTS: REQ-NTF-003
    #[test]
    fn a_task_that_waits_for_a_message_although_it_has_a_notification_halts_the_system() {
        let waits = store(TaskState::Receiving(None));
        assert!(!notices(true, |kernel| kernel.states[0] = waits));
        for bit in 0..u32::BITS {
            assert!(notices(true, |kernel| {
                kernel.states[0] = waits;
                kernel.pending[0] = 1 << bit;
            }));
        }
    }
}
