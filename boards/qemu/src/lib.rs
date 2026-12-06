//! The QEMU boards: what the scenarios in `src/bin` have in common.
//!
//! A scenario is a set of tasks, described in the file of its name in
//! `systems/`. The build script lays each system out in the memory of the
//! machine; this crate builds the kernel around the resulting tables, and
//! prints a line for every change of the running task and one when the
//! system ends. `cargo xtask qemu` compares that output with the file of the
//! scenario's name in `expected/`, which is the same for every machine.

#![no_std]
#![allow(
    unsafe_code,
    reason = "A board owns the kernel's memory and the trap entry point"
)]

use core::cell::UnsafeCell;
use core::fmt::Write;
use core::mem::MaybeUninit;
use core::panic::PanicInfo;
use core::{ptr, slice};

#[cfg(target_arch = "arm")]
use dertos_arch_cortex_m::{systick::SysTick as Clock, trap};
#[cfg(target_arch = "riscv32")]
use dertos_arch_riscv32::{clint::Clint as Clock, trap};
use dertos_kernel::config::{Region, TaskConfig};
use dertos_kernel::{Board, Halt, Kernel};
use dertos_semihosting::{Console, exit};

#[cfg(target_arch = "arm")]
const CLOCK: Clock = Clock::new();
#[cfg(target_arch = "riscv32")]
// SAFETY: the QEMU `virt` machine has its CLINT at this address, and only
// the kernel uses it.
const CLOCK: Clock = unsafe { Clock::new(0x0200_0000) };

/// Clock ticks per millisecond; the clock rate differs between machines.
pub const TICKS_PER_MS: u64 = match u64::from_str_radix(env!("CLOCK_HZ"), 10) {
    Ok(hz) => hz / 1000,
    Err(_) => panic!("CLOCK_HZ is a number"),
};

/// The entry function of a task.
pub type Entry = extern "C" fn() -> !;

/// A kernel with `N` tasks.
///
/// The reset code sets it up and only the trap handler uses it afterwards.
/// Traps do not nest, so there is never more than one user.
///
/// Before `init` it is uninitialised, so it takes up no space in the image.
pub struct System<const N: usize> {
    kernel: UnsafeCell<MaybeUninit<Kernel<Qemu, N>>>,
}

// SAFETY: see above; the processor has a single core.
unsafe impl<const N: usize> Sync for System<N> {}

impl<const N: usize> System<N> {
    /// Creates the system, without tasks yet.
    #[expect(clippy::new_without_default, reason = "only ever created as a static")]
    pub const fn new() -> Self {
        Self {
            kernel: UnsafeCell::new(MaybeUninit::uninit()),
        }
    }

    /// Starts the kernel of the system that the tables describe. Task `i`
    /// starts at `entries[i]`.
    ///
    /// # Safety
    ///
    /// Must be called once, by the reset code, before the first trap, and
    /// with the tables that the build script generated for this image: the
    /// linker then keeps everything else out of the memory of the tasks.
    pub unsafe fn init(&self, tasks: &[TaskConfig; N], regions: &[Region], entries: [Entry; N]) {
        let init_stack = |tid: usize, stack: Region| {
            let (base, words) = (stack.base as *mut u32, stack.size as usize / 4);
            if base.is_null() || !base.is_aligned() {
                return None;
            }
            // SAFETY: the kernel calls this only for the stack region of a
            // task in a configuration that it has validated, so the region
            // lies in the address space and neither the kernel nor another
            // task uses it; the caller guarantees that nothing else does.
            // The pointer is aligned and not null. No reference to the
            // memory exists, because the task has not run yet.
            let stack = unsafe { slice::from_raw_parts_mut(base, words) };
            trap::init_stack(stack, *entries.get(tid)?)
        };
        let board = Qemu {
            clock: CLOCK,
            entries: 0,
        };
        // SAFETY: the caller guarantees that nothing else refers to the
        // kernel yet.
        let kernel = unsafe { &mut *self.kernel.get() };
        kernel.write(Kernel::boot(board, tasks, regions, init_stack));
    }

    /// Handles a trap. Returns the context to resume, or null to idle.
    ///
    /// # Safety
    ///
    /// Must only be called by the trap handler, after `init`, with the saved
    /// context of the interrupted task or null.
    pub unsafe fn trap(&self, code: u32, context: *mut u32) -> *mut u32 {
        // SAFETY: `init` has written the kernel. Only this function uses it
        // afterwards, and traps do not nest, so this is the only reference
        // to it. `context` comes from the trap handler as `cause` requires.
        let (kernel, cause) = unsafe {
            (
                (*self.kernel.get()).assume_init_mut(),
                trap::cause(code, context),
            )
        };
        let resume = kernel.enter(cause, context as usize);
        resume.map_or(ptr::null_mut(), |stack_pointer| stack_pointer as *mut u32)
    }
}

struct Qemu {
    clock: Clock,
    /// How often the kernel has been entered.
    entries: u32,
}

impl Board for Qemu {
    /// The kernel asks for the time once per entry, so this also counts the
    /// entries. A tickless kernel is entered only when there is something to
    /// do; a wake-up too many shows up in the count.
    fn now(&mut self) -> u64 {
        self.entries = self.entries.saturating_add(1);
        self.clock.now()
    }

    fn set_alarm(&mut self, wake_at: Option<u64>) {
        self.clock.set_alarm(wake_at);
    }

    /// Prints the time in milliseconds and the task that now runs, or `-`
    /// for idle. Console output cannot fail.
    fn switched(&mut self, now: u64, run: Option<usize>) {
        let ms = now / TICKS_PER_MS;
        let _ = match run {
            Some(tid) => writeln!(Console, "{ms} {tid}"),
            None => writeln!(Console, "{ms} -"),
        };
    }

    /// A scenario ends when every task has stopped; anything else is a
    /// failure.
    fn halt(&mut self, reason: Halt) -> ! {
        let _ = match reason {
            Halt::NothingToRun => writeln!(Console, "done after {} kernel entries", self.entries),
            Halt::KernelFault => writeln!(Console, "kernel fault"),
            Halt::BadConfig => writeln!(Console, "bad configuration"),
        };
        exit(reason == Halt::NothingToRun)
    }
}

/// Stops the calling task for good, by making a system call that does not
/// exist.
pub fn stop() -> ! {
    loop {
        dertos_user::syscall(u32::MAX, 0);
    }
}

#[panic_handler]
fn panic(_: &PanicInfo) -> ! {
    exit(false)
}
