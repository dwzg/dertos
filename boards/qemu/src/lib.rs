//! The QEMU boards: what the kernel images of the scenarios in `src/bin`
//! have in common.
//!
//! A scenario is a set of tasks, described in the file of its name in
//! `systems/`. Each task is a program of its own, in `tasks/`. The build
//! scripts lay each system out in the memory of the machine; this crate
//! builds the kernel around the resulting tables, and prints a line
//! whenever another task runs, one at every kernel entry after which none
//! runs, and one when the system ends. A system that ends with a word for
//! the first stage, or that was on trial, does not end the emulation: the
//! machine is reset, and the first stage decides what starts next
//! (ADR 0030).
//! `cargo xtask qemu` loads the kernel image and the tasks, and compares
//! that output with the file of the scenario's name in `expected/`, which
//! is the same for every machine.

#![no_std]
#![allow(
    unsafe_code,
    reason = "A board owns the kernel's memory and the trap entry point"
)]

use core::cell::UnsafeCell;
use core::mem::MaybeUninit;
use core::panic::PanicInfo;
use core::slice;

#[cfg(nucleo)]
use dertos_arch_cortex_m::rtc::Rtc as Clock;
#[cfg(all(target_arch = "arm", not(nucleo)))]
use dertos_arch_cortex_m::systick::SysTick as Clock;
#[cfg(target_arch = "arm")]
use dertos_arch_cortex_m::{
    mpu::{Protection, protect},
    nvic::Nvic as Lines,
    trap,
};
#[cfg(target_arch = "riscv32")]
use dertos_arch_riscv32::{
    clint::Clint as Clock,
    plic::Plic as Lines,
    pmp::{Protection, protect},
    trap,
};
pub use dertos_kernel::Tables;
use dertos_kernel::config::Region;
use dertos_kernel::{Board, Halt, Kernel, Mirror, Twice, entry_of};
use dertos_semihosting::{Console, exit};
pub use trap::Context;

#[cfg(nucleo)]
mod nucleo;

#[cfg(all(target_arch = "arm", not(nucleo)))]
const CLOCK: Clock = Clock::new();
/// The device's clock is its real-time clock, which counts in Stop
/// (`nucleo`).
#[cfg(nucleo)]
pub const CLOCK: Clock = Clock::new(nucleo::RTC, nucleo::RTC_LINE);
#[cfg(target_arch = "riscv32")]
// SAFETY: the QEMU `virt` machine has its CLINT at this address, and only
// the kernel uses it.
const CLOCK: Clock = unsafe { Clock::new(0x0200_0000) };

#[cfg(target_arch = "arm")]
const LINES: Lines = Lines;
#[cfg(target_arch = "riscv32")]
// SAFETY: the QEMU `virt` machine has its PLIC at this address, and only
// the kernel uses it.
const LINES: Lines = unsafe { Lines::new(0x0C00_0000) };

// `GATE`.
include!(concat!(env!("OUT_DIR"), "/machine.rs"));

/// Clock ticks per second; the clock rate differs between machines.
pub const CLOCK_HZ: u64 = match u64::from_str_radix(env!("CLOCK_HZ"), 10) {
    Ok(hz) => hz,
    Err(_) => panic!("CLOCK_HZ is a number"),
};

/// Clock ticks per millisecond, whole on the emulated machines.
const TICKS_PER_MS: u64 = CLOCK_HZ / 1000;

/// A tick that a time is given, when a millisecond is no whole number of
/// ticks. Times in milliseconds and waking times are rounded up to ticks,
/// and a time from which a waking time is taken can be a tick short of
/// its millisecond; the tick undoes that. Where a millisecond is a whole
/// number of ticks, nothing is rounded.
const ROUNDED: u64 = if CLOCK_HZ.is_multiple_of(1000) { 0 } else { 1 };

/// `dividend / divisor`, by long division one bit at a time: the library's
/// division of 64-bit numbers is not certified (ADR 0033). The divisor is
/// below 2^63.
fn divide(dividend: u64, divisor: u64) -> u64 {
    let (mut quotient, mut rest) = (0_u64, 0_u64);
    for bit in (0..u64::BITS).rev() {
        // `rest` is less than the divisor, so it keeps its top bit free.
        rest = rest << 1 | (dividend >> bit) & 1;
        quotient <<= 1;
        if rest >= divisor {
            rest = rest.wrapping_sub(divisor);
            quotient |= 1;
        }
    }
    quotient
}

/// The whole milliseconds in `ticks` of the clock.
fn milliseconds(ticks: u64) -> u64 {
    divide(ticks.saturating_add(ROUNDED).saturating_mul(1000), CLOCK_HZ)
}

/// Sets the machine up for a program that runs with every right, before
/// it does anything else: on the device, its clocks. An emulated machine
/// needs nothing.
pub fn prepare() {
    #[cfg(nucleo)]
    nucleo::start();
}

/// One number for the settings of the machine that do not change while the
/// system runs (ADR 0044). On RISC-V none is looked at.
// IMPLEMENTS: REQ-SET-001
fn settings() -> u32 {
    #[cfg(all(target_arch = "arm", not(nucleo)))]
    const CHIP: &[(usize, u32)] = &[];
    #[cfg(nucleo)]
    const CHIP: &[(usize, u32)] = nucleo::SETTINGS;
    // SAFETY: the kernel runs privileged, and the list names registers of
    // the chip that reading does not change.
    #[cfg(target_arch = "arm")]
    return unsafe { dertos_arch_cortex_m::settings::settings(CHIP) };
    #[cfg(target_arch = "riscv32")]
    return 0;
}

#[cfg(nucleo)]
pub use nucleo::{awake, backup, quick, sleep, watched};

/// Declares the kernel image of the scenario `$name`: the tables of its
/// system, the kernel for them, and the two functions that the reset code
/// and the trap handler call.
#[macro_export]
macro_rules! scenario {
    ($name:literal) => {
        // `TASKS`, `REGIONS`, `CHANNELS`, `SIGNALS`, `INTERRUPTS` and
        // `SLEEPS`.
        include!(concat!(env!("OUT_DIR"), "/", $name, "/system.rs"));

        static SYSTEM: $crate::System<{ TASKS.len() }> = $crate::System::new();

        #[unsafe(no_mangle)]
        extern "C" fn dertos_init() {
            // SAFETY: the reset code calls this once, before the first
            // trap, and the tables are the ones generated for this image.
            unsafe {
                SYSTEM.init($crate::Tables {
                    tasks: &TASKS,
                    regions: &REGIONS,
                    channels: &CHANNELS,
                    signals: &SIGNALS,
                    interrupts: &INTERRUPTS,
                    sleeps: &SLEEPS,
                    check: CHECK,
                })
            }
        }

        #[unsafe(no_mangle)]
        unsafe extern "C" fn dertos_trap(code: u32, context: *mut $crate::Context) -> u32 {
            // SAFETY: only the trap handler calls this, with what `trap`
            // requires.
            unsafe { SYSTEM.trap(code, context) }
        }

        /// The hardware reports a failure, whatever runs.
        #[cfg(target_arch = "arm")]
        #[unsafe(no_mangle)]
        extern "C" fn dertos_nmi() {
            $crate::failed()
        }
    };
}

/// A kernel with `N` tasks, what the memory protection unit holds while
/// each of them runs, and whose regions it holds now (`N` before the first
/// task runs: none), which are kept twice as the kernel keeps its own
/// values (ADR 0024).
///
/// The reset code sets it up and only the trap handler uses it afterwards.
/// Traps do not nest, so there is never more than one user.
///
/// Before `init` it is uninitialised, so it takes up no space in the image.
pub struct System<const N: usize> {
    kernel: UnsafeCell<MaybeUninit<Kernel<'static, Qemu, N>>>,
    protection: UnsafeCell<MaybeUninit<[Twice<Protection>; N]>>,
    loaded: UnsafeCell<MaybeUninit<Twice<usize>>>,
}

// SAFETY: see above; the processor has a single core.
unsafe impl<const N: usize> Sync for System<N> {}

impl<const N: usize> System<N> {
    /// Creates the system, without tasks yet.
    #[expect(clippy::new_without_default, reason = "only ever created as a static")]
    pub const fn new() -> Self {
        Self {
            kernel: UnsafeCell::new(MaybeUninit::uninit()),
            protection: UnsafeCell::new(MaybeUninit::uninit()),
            loaded: UnsafeCell::new(MaybeUninit::uninit()),
        }
    }

    /// Starts the kernel of the system that the tables describe.
    ///
    /// # Safety
    ///
    /// Must be called once, by the reset code, before the first trap, and
    /// with the tables that the build script generated for this image: the
    /// regions of the tasks are then memory, and the linker keeps the
    /// kernel out of it.
    pub unsafe fn init(&self, tables: Tables<'static, N>) {
        prepare();
        if let Some((register, bits)) = GATE {
            // SAFETY: the machine has this register, which the kernel may
            // write; it decides who reaches the devices, and is no memory.
            unsafe { core::ptr::write_volatile(register as *mut u32, bits) };
        }
        // SAFETY: the caller guarantees that nothing else refers to the
        // kernel or to what is kept of the protection unit yet, and no task
        // runs, so that none loses its regions.
        let (kernel, protection) = unsafe {
            Protection::NONE.load();
            (*self.loaded.get()).write(Twice::new(N));
            (&mut *self.kernel.get(), &mut *self.protection.get())
        };
        let board = Qemu {
            clock: Twice::new(CLOCK),
            lines: Twice::new(LINES),
            entries: Twice::new(0),
            time: Twice::new(0),
            settings: Twice::new(settings()),
        };
        // A system with a task whose regions the protection unit cannot
        // hold exactly does not start.
        protection.write(core::array::from_fn(|tid| {
            match protect(tables.regions, tid) {
                Some(exact) => Twice::new(exact),
                None => stop(Halt::BadConfig, None),
            }
        }));
        kernel.write(Kernel::boot(board, tables));
        // Kernel time begins when the kernel has started, as it does on
        // the Cortex-M machines, whose clock stands still until then.
        #[cfg(target_arch = "riscv32")]
        {
            let mut clock = CLOCK;
            clock.restart();
        }
    }

    /// Handles a trap. `context` holds the registers of what was
    /// interrupted. Returns 1 if a task is to be resumed: its registers are
    /// then in `context`, and its regions are the only memory that a task
    /// can reach. Returns 0 to idle. Halts if what is kept for the
    /// protection unit has changed since it was written, or if the unit
    /// does not hold any more what it was given last.
    ///
    /// # Safety
    ///
    /// Must only be called by the trap handler, after `init`, with the
    /// context that the handler saved.
    // IMPLEMENTS: REQ-MPU-005
    // IMPLEMENTS: REQ-MPU-006
    pub unsafe fn trap(&self, code: u32, context: *mut Context) -> u32 {
        // SAFETY: `init` has written all that the system keeps. Only this
        // function uses it afterwards, and traps do not nest, so these are
        // the only references to it, and to the context on the kernel's
        // stack.
        let (kernel, protection, loaded, context) = unsafe {
            (
                (*self.kernel.get()).assume_init_mut(),
                (*self.protection.get()).assume_init_ref(),
                (*self.loaded.get()).assume_init_mut(),
                &mut *context,
            )
        };
        #[cfg(nucleo)]
        {
            nucleo::awake();
            nucleo::report_again();
        }
        let now = protection.get(read(*loaded));
        let now = now.map_or(Protection::NONE, |regions| read(*regions));
        // SAFETY: the kernel runs privileged.
        if !unsafe { now.held() } {
            stop(Halt::StateCorrupt, None);
        }
        let stack = context.stack();
        let Some(tid) = kernel.enter(trap::decode(code), context, stack) else {
            return 0;
        };
        let Some(regions) = protection.get(tid).and_then(Twice::get) else {
            stop(Halt::StateCorrupt, None);
        };
        // SAFETY: the kernel runs privileged, and these are the regions of
        // the task that it resumes.
        unsafe { regions.load() };
        loaded.set(tid);
        1
    }
}

/// Prepares task `tid` for a run from its start, on its stack region
/// `stack`: it starts where its code starts.
// IMPLEMENTS: REQ-TSK-001
fn start(regions: &[Region], tid: usize, stack: Region) -> Option<Context> {
    let (base, bytes) = (stack.base as *mut u32, stack.size as usize);
    if base.is_null() || !base.is_aligned() || base.addr().checked_add(bytes).is_none() {
        return None;
    }
    // SAFETY: only the kernel that `init` boots calls this, and only for
    // the stack region of a task in a configuration that it has validated,
    // so neither the kernel nor another task uses the region; the caller of
    // `init` guarantees that it is memory and that nothing else uses it.
    // The pointer is aligned and not null, and the region does not wrap
    // around. No reference to the memory exists, because the task does not
    // run: it has not started yet, or it has faulted.
    let stack = unsafe { slice::from_raw_parts_mut(base, bytes / 4) };
    Context::new(stack, entry_of(regions, tid)?)
}

/// Halts because the hardware reports a failure: the Arm processors have
/// an interrupt for that, which nothing holds back. It may have come in the
/// middle of a kernel entry, so nothing that the kernel or the board keeps
/// is used (ADR 0038).
// IMPLEMENTS: REQ-FLT-003
pub fn failed() -> ! {
    stop(Halt::HardwareFailure, None)
}

/// What the board keeps, each value twice (ADR 0024).
struct Qemu {
    clock: Twice<Clock>,
    lines: Twice<Lines>,
    /// How often the kernel has been entered.
    entries: Twice<u32>,
    /// The time of the entry at hand.
    time: Twice<u64>,
    /// The settings of the machine when the kernel started.
    settings: Twice<u32>,
}

/// What `kept` holds. Halts if its two copies do not fit each other any
/// more.
// IMPLEMENTS: REQ-KRN-004
fn read<T: Mirror>(kept: Twice<T>) -> T {
    match kept.get() {
        Some(value) => value,
        None => stop(Halt::StateCorrupt, None),
    }
}

/// Resets the machine, as a watchdog or the supply would reset a device.
/// Memory keeps what it holds.
fn reset() -> ! {
    // The Arm machines: the processor's own request for a reset of the
    // system, with the key that the register wants. The RISC-V machine: a
    // device of the emulator that is there for this.
    #[cfg(target_arch = "arm")]
    const RESET: (usize, u32) = (0xE000_ED0C, 0x05FA_0004);
    #[cfg(target_arch = "riscv32")]
    const RESET: (usize, u32) = (0x0010_0000, 0x7777);
    // The emulator's clock counts instructions, and it moves the clock on
    // to the next alarm while it resets the machine. The kernel has set
    // the alarm to never, because nothing is left to wake: a millisecond
    // from now is near enough.
    let mut clock = CLOCK;
    let now = clock.now();
    clock.set_alarm(Some(now.saturating_add(TICKS_PER_MS)));
    // SAFETY: the machine has this register, which the kernel may write,
    // and it is no memory.
    unsafe { core::ptr::write_volatile(RESET.0 as *mut u32, RESET.1) };
    // The emulator resets the machine within a few instructions.
    loop {
        core::hint::spin_loop();
    }
}

/// Prints why the system stops, and ends the emulation. A scenario ends
/// when every task has stopped, or when the fault of a task means the safe
/// state, after `entries` kernel entries; anything else is a failure, and
/// so is an end whose count of entries has been lost. If every task has
/// stopped and the system has left the first stage a word or was on trial,
/// the machine is reset instead.
fn stop(reason: Halt, entries: Option<u32>) -> ! {
    let after = |what, entries: u32| {
        Console
            .text(what)
            .number(entries.into())
            .text(" kernel entries\n")
    };
    match (reason, entries) {
        (Halt::KernelFault, _) => Console.text("kernel fault\n"),
        (Halt::BadConfig, _) => Console.text("bad configuration\n"),
        (Halt::BadImage, _) => Console.text("bad image\n"),
        (Halt::HardwareFailure, _) => Console.text("hardware failure\n"),
        (Halt::NothingToRun, Some(entries)) => after("done after ", entries),
        (Halt::TaskFault, Some(entries)) => after("safe state after ", entries),
        (Halt::StateCorrupt, _) | (_, None) => Console.text("kernel state corrupt\n"),
    };
    if matches!(reason, Halt::NothingToRun) && dertos_qemu_update::pending() {
        reset();
    }
    exit(matches!(
        (reason, entries),
        (Halt::NothingToRun | Halt::TaskFault, Some(_))
    ))
}

impl Board for Qemu {
    type Registers = Context;

    fn start(&mut self, regions: &[Region], tid: usize, stack: Region) -> Option<Context> {
        start(regions, tid, stack)
    }

    /// The kernel asks for the time once per entry, so this also counts the
    /// entries. A tickless kernel is entered only when there is something to
    /// do; a wake-up too many shows up in the count. And it looks at the
    /// settings of the machine: halts if one is not as it was at the start.
    // IMPLEMENTS: REQ-SET-001
    fn now(&mut self) -> u64 {
        if settings() != read(self.settings) {
            stop(Halt::StateCorrupt, None);
        }
        let mut clock = read(self.clock);
        let now = clock.now();
        self.clock.set(clock);
        self.entries.set(read(self.entries).saturating_add(1));
        self.time.set(now);
        now
    }

    fn set_alarm(&mut self, wake_at: Option<u64>) {
        let mut clock = read(self.clock);
        clock.set_alarm(wake_at);
        self.clock.set(clock);
    }

    /// On the device the kernel's clock interrupts on a line of its own,
    /// which is no device's: its entry is the timer's.
    fn claim(&mut self) -> Option<u32> {
        let mut lines = read(self.lines);
        #[cfg(nucleo)]
        if lines.active() == Some(read(self.clock).line()) {
            return None;
        }
        lines.claim()
    }

    fn enable(&mut self, line: u32) {
        read(self.lines).enable(line);
    }
    fn read(&self, address: u32) -> u8 {
        // SAFETY: the kernel reads only code regions of the configuration
        // that it has validated, and the caller of `init` guarantees that
        // those are memory. It is flash, or stands in for it: nothing
        // writes it while the system runs, and reading it has no effect.
        // The read is volatile because the address need not be one that a
        // reference can have: the kernel's code begins at address zero on
        // one of the machines.
        unsafe { core::ptr::read_volatile(address as *const u8) }
    }

    /// Prints the time in milliseconds and the task that now runs.
    fn switched(&mut self, now: u64, run: Option<usize>) {
        if let Some(tid) = run {
            Console
                .number(milliseconds(now))
                .text(" ")
                .number(tid as u64)
                .text("\n");
        }
    }

    /// Prints the time in milliseconds, `-` for no task, and how deep the
    /// machine may sleep. The emulator only ever waits; the device sleeps
    /// so deep.
    fn idle(&mut self, depth: usize) {
        Console
            .number(milliseconds(read(self.time)))
            .text(" - ")
            .number(depth as u64)
            .text("\n");
        #[cfg(nucleo)]
        nucleo::sleep(depth);
    }

    fn halt(&mut self, reason: Halt) -> ! {
        stop(reason, self.entries.get())
    }
}

#[panic_handler]
fn panic(_: &PanicInfo) -> ! {
    exit(false)
}
