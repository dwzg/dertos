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
//! Before it uses its own state, it checks that the state is as every entry
//! of the core leaves it (ADR 0010). The state is therefore kept as plain
//! numbers, so that whatever a hardware fault has made of it can be
//! examined. Every one of them, and the registers of every task, is kept
//! twice, the second time with every bit inverted, and used only if the
//! two copies still fit ([`Twice`], ADR 0024).
//!
//! The architecture crates turn hardware traps into [`Trap`] values and
//! save and restore registers, which the kernel keeps in its own memory
//! ([`Registers`]); a board supplies the clock through [`Board`]. The
//! kernel reads nothing from the memory of a task.

#![no_std]
#![forbid(unsafe_code)]

mod twice;

use core::ops::Range;
pub use dertos_core::config;
pub use twice::{Mirror, Twice};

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
/// kernel memory. The kernel keeps them twice ([`Mirror`]).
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
pub trait Registers: Mirror {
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
    /// checksum does not fit, before any task has run or at a later check.
    BadImage,
    /// The kernel's state is not as every kernel entry leaves it: its
    /// memory has changed by a fault of the hardware, or by an attack on it.
    StateCorrupt,
    /// A task has faulted whose fault means the safe state of the system.
    TaskFault,
    /// The hardware says that it has failed, whatever ran at the time: its
    /// flash cannot read a place, for one. Not the kernel but the board
    /// learns of it, by a trap that nothing holds back, which may come in
    /// the middle of a kernel entry.
    HardwareFailure,
}

/// The registers with which task `tid` starts.
fn started<B: Board>(
    board: &mut B,
    config: &[TaskConfig],
    regions: &[Region],
    tid: usize,
) -> Option<B::Registers> {
    let stack = regions.get(config.get(tid)?.stack)?;
    board.start(regions, tid, *stack)
}

/// Whether the code region `code` holds an image and its trailer: the last
/// two words of the region are the number of bytes of the image, which
/// starts where the region starts, and the checksum of those bytes
/// (ADR 0022). An image has at least one byte, so a region that holds only
/// zeros holds none.
// IMPLEMENTS: REQ-IMG-004
fn intact(board: &impl Board, code: &Region) -> bool {
    part(board, code, (0, NONE), u32::MAX) == Part::Intact
}

/// What reading a part of an image has shown.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Part {
    /// The image goes on: how many of its bytes are read, and their
    /// checksum.
    More(u32, u32),
    /// It has been read to its end, and is intact.
    Intact,
    /// It is not intact.
    Changed,
}

/// Reads on in the image that the code region `code` holds, from where
/// `read` of its bytes have been read, whose checksum is `sum`, and no more
/// than `bytes` of them. The trailer is read anew each time.
// IMPLEMENTS: REQ-IMG-004
// IMPLEMENTS: REQ-CHK-001
fn part(board: &impl Board, code: &Region, (read, sum): (u32, u32), bytes: u32) -> Part {
    let byte = |offset: u32| board.read(code.base.wrapping_add(offset));
    let word = |offset: u32| u32::from_le_bytes([0, 1, 2, 3].map(|i| byte(offset.wrapping_add(i))));
    let Some(room) = code.size.checked_sub(TRAILER) else {
        return Part::Changed;
    };
    let length = word(room);
    if length == 0 || length > room {
        return Part::Changed;
    }
    // Whatever the length says, nothing outside the region is read.
    let end = read.saturating_add(bytes).min(length).min(room);
    let sum = (read..end).fold(sum, |sum, offset| with(sum, byte(offset)));
    if end < length {
        Part::More(end, sum)
    } else if sum == word(room.wrapping_add(4)) {
        Part::Intact
    } else {
        Part::Changed
    }
}

/// The regions that can be executed, each of which holds an image: the
/// code of the kernel and that of every task.
fn images(regions: &[Region]) -> impl Iterator<Item = &Region> {
    let code = |region: &&Region| matches!(region.access, Access::ReadExecute);
    regions.iter().filter(code)
}

/// What `current` holds while no task runs. No task has this index.
const IDLE: usize = usize::MAX;

/// What a board provides to the kernel.
///
/// The kernel keeps what it keeps between two entries twice ([`Twice`]).
/// A board does the same with what it keeps: the kernel cannot do it for
/// the board (REQ-KRN-004).
pub trait Board {
    /// The registers of a task, as the architecture of the board saves
    /// them.
    type Registers: Registers;

    /// Prepares a task for a run from its start: given the regions of the
    /// system, the task's index and its stack region, returns the registers
    /// to start the task with, or `None` if the region cannot hold a stack.
    /// The kernel calls it only for a configuration that is valid, in which
    /// the region is private, writable memory of that task, and only while
    /// the task does not run: before its first run, and when it is
    /// restarted.
    fn start(&mut self, regions: &[Region], tid: usize, stack: Region) -> Option<Self::Registers>;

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
    /// code regions of a configuration that is valid: before the first task
    /// runs, and at an entry at which it checks a part of the images again.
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
    /// state here. What it must do (ADR 0026):
    ///
    /// - It does not return, and no task runs again.
    /// - It first brings the outputs of the product to their safe values,
    ///   with nothing but the processor and the registers of devices. The
    ///   reason may be that the memory of the kernel has changed: nothing
    ///   in memory is to be trusted that is not kept twice and compared.
    /// - It takes no trap. It is called with interrupts off, and leaves
    ///   them off.
    /// - What it calls can be followed by the check of the kernel's stack,
    ///   and what it needs of the stack is part of the bound (ADR 0025).
    /// - It then stays where it is or resets the machine, as the product
    ///   decides.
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
    /// How the system is checked again while it runs.
    pub check: Check,
}

/// How a system is checked again while it runs: a part of it at a time
/// (REQ-CHK-001).
#[derive(Clone, Copy, PartialEq)]
pub struct Check {
    /// The longest time, in ticks, from one part to the next.
    pub every: u64,
    /// The most bytes of an image that are read for one part, while nothing
    /// else can run.
    pub bytes: u32,
}

/// The [`Check`] of a system that is checked only when it starts: its time
/// is so long that it never passes.
pub const NEVER: Check = Check {
    every: u64::MAX,
    bytes: 0,
};

/// How far the kernel has come in checking the images again, one after the
/// other and over again.
#[derive(Clone, Copy, PartialEq)]
struct Round {
    /// When the last part was due.
    due: u64,
    /// Which of the images comes next or is being read, how many of its
    /// bytes are read, and their checksum.
    image: usize,
    read: u32,
    sum: u32,
}

impl Mirror for Round {
    type Image = Self;

    fn mirror(self) -> Self {
        Self {
            due: !self.due,
            image: !self.image,
            read: !self.read,
            sum: !self.sum,
        }
    }
}

/// What the kernel keeps of a task between two entries, apart from its
/// registers.
#[derive(Clone, Copy, PartialEq)]
struct Kept {
    /// The state of the task, in the form that can be examined: the three
    /// numbers of a [`Stored`].
    kind: u8,
    time: u64,
    partner: usize,
    /// The notifications that the task has not taken yet.
    pending: u32,
    /// What the task has left of its budget, and until when.
    left: u64,
    until: u64,
}

impl Kept {
    fn new(state: TaskState, pending: u32, left: u64, until: u64) -> Self {
        let Stored {
            kind,
            time,
            partner,
        } = store(state);
        Self {
            kind,
            time,
            partner,
            pending,
            left,
            until,
        }
    }
}

impl Mirror for Kept {
    type Image = Self;

    fn mirror(self) -> Self {
        Self {
            kind: !self.kind,
            time: !self.time,
            partner: !self.partner,
            pending: !self.pending,
            left: !self.left,
            until: !self.until,
        }
    }
}

/// The addresses and lengths of the tables and the two numbers of the
/// check, each inverted.
impl<const N: usize> Mirror for Tables<'_, N> {
    type Image = ([usize; 11], u64, u32);

    fn mirror(self) -> Self::Image {
        let Self {
            tasks,
            regions,
            channels,
            signals,
            interrupts,
            sleeps,
            check,
        } = self;
        let places = [
            tasks.as_ptr().addr(),
            regions.as_ptr().addr(),
            regions.len(),
            channels.as_ptr().addr(),
            channels.len(),
            signals.as_ptr().addr(),
            signals.len(),
            interrupts.as_ptr().addr(),
            interrupts.len(),
            sleeps.as_ptr().addr(),
            sleeps.len(),
        ];
        (places.map(|place| !place), !check.every, !check.bytes)
    }
}

/// The kernel: the configuration, the state of each task, the saved
/// registers of each task (which the architecture of the board defines),
/// and the board it runs on. Everything but the board is kept twice; a
/// board sees to what it keeps itself.
pub struct Kernel<'a, B: Board, const N: usize> {
    board: B,
    tables: Twice<Tables<'a, N>>,
    tasks: [Twice<Kept>; N],
    contexts: [Twice<B::Registers>; N],
    /// The task that runs, or [`IDLE`].
    current: Twice<usize>,
    /// When the kernel was last entered.
    last: Twice<u64>,
    /// How far the check of the images has come, and when it goes on.
    round: Twice<Round>,
}

impl<'a, B: Board, const N: usize> Kernel<'a, B, N> {
    /// Creates the kernel of the system that `tables` describe, or halts
    /// if the validator does not accept them, or if a region that can be
    /// executed does not hold an intact image: the code of the kernel and
    /// that of every task. Every interrupt of the table is let through
    /// from now on. Halts as well if `start` cannot prepare a task.
    // IMPLEMENTS: REQ-CFG-004
    // IMPLEMENTS: REQ-IMG-004
    // IMPLEMENTS: REQ-IRQ-003
    pub fn boot(mut board: B, tables: Tables<'a, N>) -> Self {
        let Tables { tasks, regions, .. } = tables;
        if !validate(tasks, regions, tables.channels) {
            board.halt(Halt::BadConfig);
        }
        if !images(regions).all(|code| intact(&board, code)) {
            board.halt(Halt::BadImage);
        }
        let contexts = core::array::from_fn(|tid| match started(&mut board, tasks, regions, tid) {
            Some(context) => Twice::new(context),
            None => board.halt(Halt::BadConfig),
        });
        for interrupt in tables.interrupts {
            board.enable(interrupt.line);
        }
        // Every task is due at time zero and none runs: a state that the
        // check at the first entry accepts, and that the first entry turns
        // into every task being runnable. No period of a budget has begun:
        // each begins when its task first runs.
        let due = Kept::new(TaskState::Sleeping(0), 0, 0, 0);
        Self {
            board,
            tables: Twice::new(tables),
            tasks: [Twice::new(due); N],
            contexts,
            current: Twice::new(IDLE),
            last: Twice::new(0),
            round: Twice::new(Round {
                due: 0,
                image: 0,
                read: 0,
                sum: NONE,
            }),
        }
    }

    /// Checks again, if the time for it has come, a part of what is
    /// otherwise checked only when the system starts or when it is used:
    /// the next bytes of the images, of which there is one for the kernel
    /// and one for every task, and the registers of every task, whether it
    /// will run again or not. After the last image it begins again with the
    /// first. Halts if an image has changed, which shows when its last part
    /// is read, or if the two copies of the registers of a task do not fit
    /// each other. Returns when the next part is due: the time between two
    /// parts after this one was, so that they do not come later and later,
    /// or after now if the kernel is later than that.
    // IMPLEMENTS: REQ-CHK-001
    fn check(&mut self, tables: &Tables<'a, N>, now: u64) -> u64 {
        let Check { every, bytes } = tables.check;
        let Round {
            due,
            image,
            read,
            sum,
        } = self.read(self.round);
        let due = due.saturating_add(every);
        if now < due {
            return due;
        }
        if self.contexts.iter().any(|kept| kept.get().is_none()) {
            self.board.halt(Halt::StateCorrupt);
        }
        let there = |image| images(tables.regions).nth(image);
        let (image, read, sum) = match there(image) {
            Some(code) => match part(&self.board, code, (read, sum), bytes) {
                Part::More(read, sum) => (image, read, sum),
                Part::Intact => {
                    let next = image.wrapping_add(1);
                    (there(next).map_or(0, |_| next), 0, NONE)
                }
                Part::Changed => self.board.halt(Halt::BadImage),
            },
            None => (0, 0, NONE),
        };
        let late = now.saturating_sub(due) >= every;
        let due = if late { now } else { due };
        self.round.set(Round {
            due,
            image,
            read,
            sum,
        });
        due.saturating_add(every)
    }

    /// The task table that the kernel left at its last entry, the task
    /// that has run since, and the time of that entry. Halts if what is
    /// kept has changed since, or is not as every entry leaves it.
    // IMPLEMENTS: REQ-KRN-003
    // IMPLEMENTS: REQ-KRN-004
    fn resume(&mut self, tables: &Tables<'a, N>) -> ([Task; N], Option<usize>, u64) {
        let mut tasks = tables.tasks.map(|task| Task {
            priority: task.priority,
            on_fault: task.on_fault,
            depth: task.depth,
            budget: task.budget,
            left: 0,
            until: 0,
            state: TaskState::Faulted,
            pending: 0,
        });
        for (task, kept) in tasks.iter_mut().zip(&self.tasks) {
            let state = kept.get().and_then(|kept| {
                (task.pending, task.left, task.until) = (kept.pending, kept.left, kept.until);
                restore(Stored {
                    kind: kept.kind,
                    time: kept.time,
                    partner: kept.partner,
                })
            });
            match state {
                Some(state) => task.state = state,
                None => self.board.halt(Halt::StateCorrupt),
            }
        }
        let (current, last) = (self.read(self.current), self.read(self.last));
        let current = (current != IDLE).then_some(current);
        if !consistent(&tasks, tables.channels, current, last) {
            self.board.halt(Halt::StateCorrupt);
        }
        (tasks, current, last)
    }

    /// What `kept` holds. Halts if its two copies do not fit each other
    /// any more.
    // IMPLEMENTS: REQ-KRN-004
    fn read<T: Mirror>(&mut self, kept: Twice<T>) -> T {
        match kept.get() {
            Some(value) => value,
            None => self.board.halt(Halt::StateCorrupt),
        }
    }

    /// The registers of task `tid` as they were last saved, or `None` if
    /// there is no such task. Halts if they have changed since.
    fn saved(&mut self, tid: usize) -> Option<B::Registers> {
        let saved = *self.contexts.get(tid)?;
        Some(self.read(saved))
    }

    /// Keeps `context` as the registers of task `tid`.
    fn save(&mut self, tid: usize, context: B::Registers) {
        if let Some(saved) = self.contexts.get_mut(tid) {
            saved.set(context);
        }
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
    // IMPLEMENTS: REQ-KRN-004
    // IMPLEMENTS: REQ-IPC-005
    // IMPLEMENTS: REQ-NTF-004
    // IMPLEMENTS: REQ-IRQ-003
    // IMPLEMENTS: REQ-SUP-003
    // IMPLEMENTS: REQ-SLP-004
    // IMPLEMENTS: REQ-BUD-005
    // IMPLEMENTS: REQ-CHK-002
    pub fn enter(
        &mut self,
        trap: Trap,
        context: &mut B::Registers,
        stack: Range<u64>,
    ) -> Option<usize> {
        let tables = self.read(self.tables);
        let Tables {
            tasks: config,
            regions,
            ..
        } = tables;
        let now = self.board.now();
        let (mut tasks, current, last) = self.resume(&tables);
        let check_at = self.check(&tables, now);
        if let Some(tid) = current {
            self.save(tid, *context);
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
            tables.channels,
            tables.signals,
            tables.interrupts,
            tables.sleeps,
            event,
            last,
            now,
        );
        for (kept, task) in self.tasks.iter_mut().zip(&tasks) {
            kept.set(Kept::new(task.state, task.pending, task.left, task.until));
        }
        self.last.set(now);
        self.current.set(decision.run.unwrap_or(IDLE));
        self.perform(decision.effect, &tables);

        let Some(depth) = decision.sleep else {
            self.board.halt(Halt::NothingToRun);
        };
        // The kernel is entered for the next part of the check as for a
        // task that is due.
        let check_at = (check_at != NEVER.every).then_some(check_at);
        let wake_at = match (decision.wake_at, check_at) {
            (Some(due), Some(check_at)) => Some(due.min(check_at)),
            (due, None) => due,
            (None, check_at) => check_at,
        };
        self.board.set_alarm(wake_at);
        if decision.run != current {
            self.board.switched(now, decision.run);
        }
        if decision.run.is_none() {
            self.board.idle(depth);
        }
        *context = decision.run.and_then(|tid| self.saved(tid))?;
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
    fn perform(&mut self, effect: Effect, tables: &Tables<'a, N>) {
        let (to, words) = match effect {
            Effect::Nothing => return,
            Effect::Enable { line } => return self.board.enable(line),
            Effect::Halt => self.board.halt(Halt::TaskFault),
            Effect::Restart { task } => {
                match started(&mut self.board, tables.tasks, tables.regions, task) {
                    Some(context) => self.save(task, context),
                    // The task started on this stack before, so the
                    // configuration is not what it was then.
                    None => self.board.halt(Halt::StateCorrupt),
                }
                return;
            }
            Effect::Message { from, to } => {
                let (Some(sender), Ok(name)) = (self.saved(from), u32::try_from(from)) else {
                    return;
                };
                let [_, _, first, second, third, fourth] = sender.words();
                (to, [OK, name, first, second, third, fourth])
            }
            Effect::Notification { to, bits } => (to, [NOTIFIED, 0, bits, 0, 0, 0]),
        };
        if let Some(mut receiver) = self.saved(to) {
            receiver.set_words(words);
            self.save(to, receiver);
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
        /// How a task is started, if not at the top of its stack.
        start: Option<Start>,
    }

    /// How a board of these tests starts a task.
    type Start = fn(&[Region], usize, Region) -> Option<Context>;

    /// Where the memory for code begins in these tests.
    const FLASH: u32 = 0x8000;

    impl Board for &mut TestBoard {
        type Registers = Context;

        fn start(&mut self, regions: &[Region], tid: usize, stack: Region) -> Option<Context> {
            match self.start {
                Some(start) => start(regions, tid, stack),
                None => Some(at(u64::from(stack.base) + u64::from(stack.size))),
            }
        }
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
            check: NEVER,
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

    impl Mirror for Context {
        type Image = Self;

        fn mirror(self) -> Self {
            Self {
                stack_pointer: !self.stack_pointer,
                words: self.words.map(|word| !word),
            }
        }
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

    type TestKernel<'a> = Kernel<'a, &'a mut TestBoard, 2>;

    /// A kernel for `TASKS`, each starting at the top of its stack.
    fn boot(board: &mut TestBoard) -> TestKernel<'_> {
        Kernel::boot(board, tables(&TASKS, &REGIONS))
    }

    /// A kernel on `board` for the system that `tables` describe, whose
    /// tasks start as `start` says.
    fn starting<'a>(
        board: &'a mut TestBoard,
        tables: Tables<'a, 2>,
        start: Start,
    ) -> TestKernel<'a> {
        board.start = Some(start);
        Kernel::boot(board, tables)
    }

    /// What the kernel keeps of task `tid`.
    fn kept(kernel: &TestKernel, tid: usize) -> Kept {
        kernel.tasks[tid].get().expect("the copies fit")
    }

    /// Changes what the kernel keeps of task `tid`, in both copies: a
    /// change that only the check of the state can notice.
    fn rewrite(kernel: &mut TestKernel, tid: usize, change: impl FnOnce(&mut Kept)) {
        let mut kept = kept(kernel, tid);
        change(&mut kept);
        kernel.tasks[tid] = Twice::new(kept);
    }

    /// Makes `state` what the kernel keeps as the state of task `tid`.
    fn keep(kernel: &mut TestKernel, tid: usize, state: TaskState) {
        let stored = store(state);
        rewrite(kernel, tid, |kept| {
            (kept.kind, kept.time, kept.partner) = (stored.kind, stored.time, stored.partner);
        });
    }

    /// The notifications that the kernel keeps for each task.
    fn pending(kernel: &TestKernel) -> [u32; 2] {
        [0, 1].map(|tid| kept(kernel, tid).pending)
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
            starting(board, tables, |_, _, stack| Some(at(u64::from(stack.base))));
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
            assert_eq!(pending(&kernel), [0, 0]);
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
        let mut kernel: TestKernel = starting(&mut board, tables(&tasks, &REGIONS), |_, _, s| {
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
        assert_eq!(pending(&kernel), [0, 0b1]);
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
        let start: Start = |regions, tid, stack| {
            // The region is the one that the configuration names.
            assert_eq!((regions[tid].base, stack.size), (stack.base, 0x100));
            Some(at(u64::from(stack.base)))
        };
        let mut kernel: TestKernel = starting(&mut board, tables(&TASKS, &REGIONS), start);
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
        let _: TestKernel = starting(&mut board, tables(&TASKS, &regions), |_, _, _| {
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
        let _: TestKernel = starting(&mut board, tables, |_, _, _| {
            unreachable!("no stack is touched before the configuration is known to be valid")
        });
    }

    // TESTS: REQ-CFG-004
    #[test]
    #[should_panic(expected = "halt: BadConfig")]
    fn halts_when_a_task_cannot_start_on_its_stack() {
        let mut board = TestBoard::default();
        let _: TestKernel = starting(&mut board, tables(&TASKS, &REGIONS), |_, tid, _| {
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
        let _: TestKernel = starting(&mut board, tables(&TASKS, &regions), |_, _, stack| {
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
        let _: TestKernel = starting(&mut board, tables(&TASKS, &regions), |_, _, _| {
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
        let start: Start = |_, _, stack| STARTS.get().then_some(at(u64::from(stack.base)));
        let mut kernel: TestKernel = starting(board, tables(&SUPERVISED, &REGIONS), start);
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
                let change = |kernel: &mut TestKernel| {
                    rewrite(kernel, tid, |kept| kept.kind ^= 1 << bit);
                };
                assert!(notices(false, change));
                assert!(notices(true, change));
            }
        }
    }

    /// Makes `current` what the kernel keeps as the task that runs.
    fn run(kernel: &mut TestKernel, current: usize) {
        kernel.current = Twice::new(current);
    }

    // TESTS: REQ-KRN-003
    #[test]
    fn a_changed_bit_in_the_running_task_halts_the_system() {
        for bit in 0..usize::BITS {
            assert!(notices(false, |kernel| run(kernel, 1 ^ 1 << bit)));
            assert!(notices(true, |kernel| run(kernel, IDLE ^ 1 << bit)));
        }
    }

    // TESTS: REQ-KRN-003
    #[test]
    fn a_state_that_the_scheduler_would_not_have_left_halts_the_system() {
        // The task that runs has faulted, or sleeps; the more urgent task
        // that sleeps is runnable; a task runs while none is runnable.
        assert!(notices(false, |kernel| keep(kernel, 1, TaskState::Faulted)));
        assert!(notices(false, |kernel| keep(
            kernel,
            1,
            TaskState::Sleeping(70)
        )));
        assert!(notices(false, |kernel| keep(
            kernel,
            0,
            TaskState::Runnable
        )));
        assert!(notices(true, |kernel| run(kernel, 1)));
        assert!(notices(true, |kernel| keep(kernel, 1, TaskState::Runnable)));
    }

    // TESTS: REQ-KRN-003
    #[test]
    fn a_time_that_the_kernel_would_not_have_left_halts_the_system() {
        // A task sleeps until a time that had passed at the last entry.
        assert!(notices(false, |kernel| rewrite(kernel, 0, |kept| kept
            .time =
            9)));
        assert!(notices(false, |kernel| kernel.last = Twice::new(51)));
        assert!(!notices(false, |kernel| kernel.last = Twice::new(50)));
        // A task that does not sleep has a time.
        assert!(notices(false, |kernel| rewrite(kernel, 1, |kept| kept
            .time =
            1)));
    }

    // TESTS: REQ-KRN-003
    // TESTS: REQ-IPC-004
    #[test]
    fn a_task_that_waits_as_the_kernel_would_not_have_let_it_halts_the_system() {
        // A task that waits for no task names one.
        assert!(notices(false, |kernel| rewrite(kernel, 1, |kept| kept
            .partner =
            1)));
        // A task waits for a task that it has no channel to.
        assert!(notices(true, |kernel| keep(
            kernel,
            0,
            TaskState::Sending(1)
        )));
    }

    // TESTS: REQ-KRN-003
    // TESTS: REQ-NTF-003
    #[test]
    fn a_task_that_waits_for_a_message_although_it_has_a_notification_halts_the_system() {
        assert!(!notices(true, |kernel| keep(
            kernel,
            0,
            TaskState::Receiving(None)
        )));
        for bit in 0..u32::BITS {
            assert!(notices(true, |kernel| {
                keep(kernel, 0, TaskState::Receiving(None));
                rewrite(kernel, 0, |kept| kept.pending = 1 << bit);
            }));
        }
    }

    // TESTS: REQ-KRN-004
    #[test]
    fn the_mirror_of_what_is_kept_of_a_task_has_every_bit_inverted() {
        let zeros = Kept {
            kind: 0,
            time: 0,
            partner: 0,
            pending: 0,
            left: 0,
            until: 0,
        };
        let ones = Kept {
            kind: u8::MAX,
            time: u64::MAX,
            partner: usize::MAX,
            pending: u32::MAX,
            left: u64::MAX,
            until: u64::MAX,
        };
        assert!(zeros.mirror() == ones && ones.mirror() == zeros);
    }

    // TESTS: REQ-KRN-004
    #[test]
    fn the_mirror_of_how_far_the_check_has_come_is_every_bit_of_it_inverted() {
        let zeros = Round {
            due: 0,
            image: 0,
            read: 0,
            sum: 0,
        };
        let ones = Round {
            due: u64::MAX,
            image: usize::MAX,
            read: u32::MAX,
            sum: u32::MAX,
        };
        assert!(zeros.mirror() == ones && ones.mirror() == zeros);
    }

    // TESTS: REQ-KRN-004
    #[test]
    fn the_mirror_of_the_tables_shows_where_each_is_and_how_long() {
        let (tasks, others) = (TASKS, TASKS);
        let regions = REGIONS;
        let (channels, signals) = ([CHANNELS[0]; 2], [SIGNALS[0]; 2]);
        let (interrupts, sleeps) = (INTERRUPTS, SLEEPS);
        let whole = Tables {
            tasks: &tasks,
            regions: &regions[..1],
            channels: &channels[..1],
            signals: &signals[..1],
            interrupts: &interrupts[..1],
            sleeps: &sleeps[..1],
            check: Check {
                every: 1000,
                bytes: 64,
            },
        };
        // Each table at another place, and with another length; and each
        // number of the check another.
        let changed = [
            Tables {
                check: Check {
                    every: 1001,
                    ..whole.check
                },
                ..whole
            },
            Tables {
                check: Check {
                    bytes: 65,
                    ..whole.check
                },
                ..whole
            },
            Tables {
                tasks: &others,
                ..whole
            },
            Tables {
                regions: &regions[1..],
                ..whole
            },
            Tables {
                regions: &regions,
                ..whole
            },
            Tables {
                channels: &channels[1..],
                ..whole
            },
            Tables {
                channels: &channels,
                ..whole
            },
            Tables {
                signals: &signals[1..],
                ..whole
            },
            Tables {
                signals: &signals,
                ..whole
            },
            Tables {
                interrupts: &interrupts[1..],
                ..whole
            },
            Tables {
                interrupts: &interrupts,
                ..whole
            },
            Tables {
                sleeps: &sleeps[1..],
                ..whole
            },
            Tables {
                sleeps: &sleeps,
                ..whole
            },
        ];
        for other in changed {
            assert!(other.mirror() != whole.mirror());
        }
        let (places, every, bytes) = whole.mirror();
        assert_eq!(
            (places[0], every, bytes),
            (!tasks.as_ptr().addr(), !1000, !64)
        );
    }

    // TESTS: REQ-KRN-004
    #[test]
    fn a_change_to_one_copy_of_what_is_kept_halts_the_system() {
        let changes: [fn(&mut Kept); 6] = [
            |kept| kept.kind ^= 1,
            |kept| kept.time ^= 1 << 40,
            |kept| kept.partner ^= 1,
            |kept| kept.pending ^= 1,
            |kept| kept.left ^= 1,
            |kept| kept.until ^= 1,
        ];
        for change in changes {
            for tid in 0..TASKS.len() {
                assert!(notices(false, |kernel| kernel.tasks[tid].damage(change)));
                assert!(notices(true, |kernel| kernel.tasks[tid].damage(change)));
            }
        }
        for idle in [false, true] {
            assert!(notices(idle, |kernel| kernel
                .last
                .damage(|last| *last ^= 1)));
            assert!(notices(idle, |kernel| kernel
                .round
                .damage(|round| round.due ^= 1)));
            assert!(notices(idle, |kernel| kernel
                .round
                .damage(|round| round.image ^= 1)));
            assert!(notices(idle, |kernel| kernel
                .round
                .damage(|round| round.read ^= 1)));
            assert!(notices(idle, |kernel| kernel
                .round
                .damage(|round| round.sum ^= 1)));
            assert!(notices(idle, |kernel| kernel
                .current
                .damage(|task| *task ^= 1)));
            assert!(notices(idle, |kernel| kernel
                .tables
                .damage(|tables| tables.regions = &tables.regions[..1])));
        }
    }

    // TESTS: REQ-KRN-004
    #[test]
    fn changed_registers_halt_the_system_when_they_are_needed() {
        let mut board = TestBoard::default();
        let mut kernel = boot(&mut board);
        enter(&mut kernel, Trap::Timer, at(0));
        kernel.board.now = 10;
        sleep(&mut kernel, 0x1F0, 50);
        kernel.contexts[0].damage(|context| context.words[5] ^= 1);
        // While the other task runs, nobody needs them.
        kernel.board.now = 20;
        assert_eq!(enter(&mut kernel, Trap::Timer, at(0x2F0)), Some(0x2F0));
        // Then their task is due.
        kernel.board.now = 50;
        let entry = AssertUnwindSafe(|| enter(&mut kernel, Trap::Timer, at(0x2F0)));
        let halt = catch_unwind(entry).expect_err("the kernel halts");
        assert_eq!(
            halt.downcast_ref::<String>().map(String::as_str),
            Some("halt: StateCorrupt")
        );
    }

    // TESTS: REQ-KRN-004
    #[test]
    fn registers_that_are_written_anew_need_not_be_as_they_were() {
        // The registers of the task that runs are replaced at the next
        // entry, whatever has become of them.
        assert!(!notices(false, |kernel| kernel.contexts[1]
            .damage(|context| context.stack_pointer ^= 1)));
    }

    /// A kernel for `TASKS`, of which task 0 has the code region `CODE`
    /// with the image "an image", and task 1 the region after it with
    /// "another", that checks three bytes of an image again every 100
    /// ticks. Task 0 sleeps until 10000 and task 1 runs. So the parts at
    /// 100, 200 and 300 are those of the first image, those at 400, 500
    /// and 600 of the second, and the one at 700 begins again.
    fn checked(board: &mut TestBoard) -> TestKernel<'_> {
        const OTHER: Region = Region {
            owner: Owner::Task(1),
            base: FLASH + CODE.size,
            ..CODE
        };
        const REGIONS: [Region; 4] = [stack(0, 0x100), CODE, stack(1, 0x200), OTHER];
        const CONFIG: [TaskConfig; 2] = [task(0, 0), task(1, 2)];
        const TABLES: Tables<2> = Tables {
            check: Check {
                every: 100,
                bytes: 3,
            },
            ..tables(&CONFIG, &REGIONS)
        };
        board.flash = [flash(b"an image"), flash(b"another")].concat();
        let mut kernel: TestKernel = Kernel::boot(board, TABLES);
        enter(&mut kernel, Trap::Timer, at(0));
        assert_eq!(sleep(&mut kernel, 0x1F0, 10_000), Some(0x300));
        kernel
    }

    /// The time of the part at which the kernel halts for a bad image when
    /// the byte at `byte` of the flash changes right after the part at
    /// `time`, if it does within two rounds.
    fn found(byte: usize, time: u64) -> Option<u64> {
        (1..=12).map(|part| time + part * 100).find(|end| {
            let mut board = TestBoard::default();
            let mut kernel = checked(&mut board);
            let entry = AssertUnwindSafe(|| {
                for now in (0..=*end).step_by(100) {
                    kernel.board.now = now;
                    assert_eq!(enter(&mut kernel, Trap::Timer, at(0x2F0)), Some(0x2F0));
                    if now == time {
                        kernel.board.flash[byte] ^= 0x10;
                    }
                }
            });
            let halt = catch_unwind(entry).err();
            let halt = halt.map(|halt| halt.downcast_ref::<String>().cloned());
            halt.is_some_and(|halt| halt.as_deref() == Some("halt: BadImage"))
        })
    }

    // TESTS: REQ-CHK-001
    #[test]
    fn a_change_is_found_when_the_image_has_been_read_to_its_end_after_it() {
        // The last part of the first image is at 300, 900 and so on, that
        // of the second at 600 and 1200.
        for byte in 0..8 {
            assert_eq!(found(byte, 0), Some(300), "byte {byte}");
            assert_eq!(found(byte, 300), Some(900), "byte {byte}");
        }
        for byte in 32..39 {
            assert_eq!(found(byte, 0), Some(600), "byte {byte}");
            assert_eq!(found(byte, 300), Some(600), "byte {byte}");
        }
        // Three bytes are read at 100: a change there after that is found
        // in the next round, one behind them in this one.
        assert_eq!(found(2, 100), Some(900));
        assert_eq!(found(3, 100), Some(300));
        // Two rounds take 1200, and nothing takes longer.
        for byte in (0..8).chain(32..39) {
            for time in (0..=600).step_by(100) {
                let found = found(byte, time).expect("it is found");
                assert!(found - time <= 1200, "byte {byte} at {time}");
            }
        }
    }

    // TESTS: REQ-CHK-001
    #[test]
    fn a_trailer_that_changes_while_its_image_is_read_is_noticed() {
        for byte in 25..32 {
            for time in [0, 100, 200] {
                let found = found(byte, time).expect("it is found");
                assert!(found <= 300, "byte {byte} at {time}");
            }
        }
        // A length that is greater and still has room is found when so many
        // bytes have been read: here 24, all that the region has.
        assert_eq!(found(24, 0), Some(800));
        // A length of three bytes less than have been read is no length of
        // which the checksum is known to be right.
        let read = (6, dertos_core::checksum::checksum(b"an ima"));
        let mut short = flash(b"an image");
        short[24] = 3;
        assert_eq!(part(&&mut holding(short), &CODE, read, 3), Part::Changed);
    }

    // TESTS: REQ-CHK-001
    #[test]
    fn no_more_of_an_image_is_read_at_once_than_declared() {
        let first = (3, dertos_core::checksum::checksum(b"an "));
        let board = &&mut holding(flash(b"an image"));
        assert_eq!(part(board, &CODE, (0, NONE), 3), Part::More(3, first.1));
        assert_eq!(part(board, &CODE, first, 5), Part::Intact);
        assert!(matches!(part(board, &CODE, first, 4), Part::More(7, _)));
    }

    // TESTS: REQ-CHK-001
    #[test]
    fn nothing_is_checked_again_before_its_time_has_come() {
        let mut board = TestBoard::default();
        let mut kernel = checked(&mut board);
        kernel.board.flash[3] ^= 0x10;
        kernel.contexts[0].damage(|context| context.words[5] ^= 1);
        kernel.board.now = 99;
        assert_eq!(enter(&mut kernel, Trap::Timer, at(0x2F0)), Some(0x2F0));
    }

    // TESTS: REQ-CHK-001
    #[test]
    #[should_panic(expected = "halt: StateCorrupt")]
    fn changed_registers_of_a_task_that_does_not_run_halt_the_system_at_the_next_check() {
        let mut board = TestBoard::default();
        let mut kernel = checked(&mut board);
        kernel.contexts[0].damage(|context| context.words[5] ^= 1);
        kernel.board.now = 100;
        enter(&mut kernel, Trap::Timer, at(0x2F0));
    }

    // TESTS: REQ-CHK-001
    #[test]
    fn the_time_to_the_next_part_counts_from_when_the_last_one_was_due() {
        let mut board = TestBoard::default();
        let mut kernel = checked(&mut board);
        // A check at 130, which was due at 100 and finds nothing.
        kernel.board.now = 130;
        assert_eq!(enter(&mut kernel, Trap::Timer, at(0x2F0)), Some(0x2F0));
        assert_eq!(kernel.board.alarm, Some(200));
        kernel.contexts[0].damage(|context| context.words[5] ^= 1);
        // None is due at 199.
        kernel.board.now = 199;
        assert_eq!(enter(&mut kernel, Trap::Timer, at(0x2F0)), Some(0x2F0));
    }

    // TESTS: REQ-CHK-001
    #[test]
    fn a_part_that_is_later_than_the_time_between_two_is_not_made_up_for() {
        let mut board = TestBoard::default();
        let mut kernel = checked(&mut board);
        // Due at 100, 200 and 300: one part at 310, and the next at 410.
        kernel.board.now = 310;
        assert_eq!(enter(&mut kernel, Trap::Timer, at(0x2F0)), Some(0x2F0));
        assert_eq!(kernel.board.alarm, Some(410));
        kernel.contexts[0].damage(|context| context.words[5] ^= 1);
        kernel.board.now = 409;
        assert_eq!(enter(&mut kernel, Trap::Timer, at(0x2F0)), Some(0x2F0));
    }

    // TESTS: REQ-CHK-002
    #[test]
    fn the_timer_is_set_for_the_next_check_or_for_a_task_that_is_due_before() {
        let mut board = TestBoard::default();
        let mut kernel = checked(&mut board);
        // Task 0 is due at 10000, the first part at 100.
        assert_eq!(kernel.board.alarm, Some(100));
        kernel.board.now = 9_950;
        assert_eq!(enter(&mut kernel, Trap::Timer, at(0x2F0)), Some(0x2F0));
        // The next part would be at 10050.
        assert_eq!(kernel.board.alarm, Some(10_000));
    }

    // TESTS: REQ-CHK-002
    #[test]
    fn a_system_that_is_never_checked_again_sets_no_timer_for_a_check() {
        let mut board = TestBoard::default();
        let mut kernel = boot(&mut board);
        enter(&mut kernel, Trap::Timer, at(0));
        assert_eq!(sleep(&mut kernel, 0x1F0, 1000), Some(0x300));
        // Only the task that sleeps needs the timer.
        assert_eq!(kernel.board.alarm, Some(1000));
    }
}
