//! The DeRTOS reference scenario on QEMU.
//!
//! Two periodic tasks of different priority run a few rounds and then stop,
//! while a background task computes and is preempted by them. The board
//! prints every change of the running task; `cargo xtask qemu` compares that
//! trace with `expected-trace.txt`, which is the same for every machine.

#![no_std]
#![no_main]
// A board owns the kernel's memory and the trap entry point.
#![allow(unsafe_code)]
// Overflow checks are on, so an overflow here fails the scenario.
#![allow(clippy::arithmetic_side_effects)]

use core::cell::UnsafeCell;
use core::fmt::Write;
use core::hint::black_box;
use core::panic::PanicInfo;
use core::ptr;

#[cfg(target_arch = "arm")]
use dertos_arch_cortex_m::{systick::SysTick as Clock, trap};
#[cfg(target_arch = "riscv32")]
use dertos_arch_riscv32::{clint::Clint as Clock, trap};
use dertos_kernel::{Board, Halt, Kernel, Task, TaskState};
use dertos_semihosting::{Console, exit};
use dertos_user::{sleep_until, syscall};

#[cfg(target_arch = "arm")]
const CLOCK: Clock = Clock::new();
#[cfg(target_arch = "riscv32")]
// SAFETY: the QEMU `virt` machine has its CLINT at this address, and only
// the kernel uses it.
const CLOCK: Clock = unsafe { Clock::new(0x0200_0000) };

/// Clock ticks per millisecond; the clock rate differs between machines.
const TICKS_PER_MS: u64 = match u64::from_str_radix(env!("CLOCK_HZ"), 10) {
    Ok(hz) => hz / 1000,
    Err(_) => panic!("CLOCK_HZ is a number"),
};

/// The tasks, most urgent first.
const ENTRIES: [extern "C" fn() -> !; TASKS] = [fast, slow, background];
const TASKS: usize = 3;
const STACK_WORDS: usize = 256;

#[repr(align(16))]
struct Stack([u32; STACK_WORDS]);

/// Memory that the reset code sets up and that only the trap handler uses
/// afterwards. Traps do not nest, so there is never more than one user.
struct TrapOwned<T>(UnsafeCell<T>);

// SAFETY: see above; the processor has a single core.
unsafe impl<T> Sync for TrapOwned<T> {}

static STACKS: TrapOwned<[Stack; TASKS]> =
    TrapOwned(UnsafeCell::new([const { Stack([0; STACK_WORDS]) }; TASKS]));
static KERNEL: TrapOwned<Option<Kernel<Qemu, TASKS>>> = TrapOwned(UnsafeCell::new(None));

struct Qemu {
    clock: Clock,
}

impl Board for Qemu {
    fn now(&mut self) -> u64 {
        self.clock.now()
    }

    fn set_alarm(&mut self, wake_at: Option<u64>) {
        self.clock.set_alarm(wake_at);
    }

    /// Prints one trace line: the time in milliseconds and the task that
    /// now runs, or `-` for idle. Console output cannot fail.
    fn switched(&mut self, now: u64, run: Option<usize>) {
        let ms = now / TICKS_PER_MS;
        let _ = match run {
            Some(tid) => writeln!(Console, "{ms} {tid}"),
            None => writeln!(Console, "{ms} -"),
        };
    }

    /// The scenario ends when every task has stopped; anything else is a
    /// failure.
    fn halt(&mut self, reason: Halt) -> ! {
        exit(reason == Halt::NothingToRun)
    }
}

// TESTS: REQ-SHL-001
// TESTS: REQ-CLK-001
// TESTS: REQ-PORT-001
/// The most urgent task: every 10 ms, three times.
extern "C" fn fast() -> ! {
    periodic(10 * TICKS_PER_MS, 3)
}

/// The less urgent task: every 25 ms, twice.
extern "C" fn slow() -> ! {
    periodic(25 * TICKS_PER_MS, 2)
}

/// The least urgent task: computes for longer than the other two take to
/// finish, so they preempt it at each of their wake-ups. A register that a
/// preemption failed to restore gives a wrong result; the task then sleeps
/// before it stops, which shows up in the trace.
extern "C" fn background() -> ! {
    const EXPECTED: u32 = churn(CHURN_ROUNDS);
    for _ in 0..CHURN_REPEATS {
        if churn(black_box(CHURN_ROUNDS)) != EXPECTED {
            sleep_until(1000 * TICKS_PER_MS);
        }
    }
    stop()
}

const CHURN_ROUNDS: u32 = 1000;
const CHURN_REPEATS: u32 = 2000;

/// Mixes eight values `rounds` times and returns their sum. The values
/// occupy most of the processor's registers.
const fn churn(rounds: u32) -> u32 {
    let mut values = [1u32, 2, 3, 4, 5, 6, 7, 8];
    let mut round = 0;
    while round < rounds {
        let mut i = 0;
        while i < values.len() {
            let next = values[(i + 1) % values.len()];
            values[i] = (values[i] ^ next).rotate_left(5).wrapping_add(round);
            i += 1;
        }
        round += 1;
    }
    let mut sum = 0u32;
    let mut i = 0;
    while i < values.len() {
        sum = sum.wrapping_add(values[i]);
        i += 1;
    }
    sum
}

/// Sleeps until the end of each of `rounds` periods, then stops.
fn periodic(period: u64, rounds: u64) -> ! {
    for round in 1..=rounds {
        sleep_until(round * period);
    }
    stop()
}

/// Stops the calling task for good, by making a system call that does not
/// exist.
fn stop() -> ! {
    loop {
        syscall(u32::MAX, 0);
    }
}

/// Called once by the reset code, before the kernel is entered for the
/// first time.
#[unsafe(no_mangle)]
extern "C" fn dertos_init() {
    let mut tasks = [Task {
        priority: 0,
        state: TaskState::Runnable,
    }; TASKS];
    let mut stack_pointers = [0; TASKS];
    // SAFETY: this runs once, before the first trap, so nothing else refers
    // to the stacks or the kernel yet.
    let (stacks, kernel) = unsafe { (&mut *STACKS.0.get(), &mut *KERNEL.0.get()) };
    for (tid, (stack, entry)) in stacks.iter_mut().zip(ENTRIES).enumerate() {
        tasks[tid].priority = tid as u8;
        stack_pointers[tid] = trap::init_stack(&mut stack.0, entry);
    }
    *kernel = Some(Kernel::new(Qemu { clock: CLOCK }, tasks, stack_pointers));
}

/// Called by the trap handler on every trap. Returns the context to resume,
/// or null to idle.
///
/// # Safety
///
/// Must only be called by the trap handler, with the saved context of the
/// interrupted task or null.
#[unsafe(no_mangle)]
unsafe extern "C" fn dertos_trap(code: u32, context: *mut u32) -> *mut u32 {
    // SAFETY: only this function uses the kernel after `dertos_init`, and
    // traps do not nest, so this is the only reference to it. `context`
    // comes from the trap handler as `cause` requires.
    let (kernel, cause) = unsafe { (&mut *KERNEL.0.get(), trap::cause(code, context)) };
    let resume = kernel
        .as_mut()
        .and_then(|kernel| kernel.enter(cause, context as usize));
    resume.map_or(ptr::null_mut(), |stack_pointer| stack_pointer as *mut u32)
}

#[panic_handler]
fn panic(_: &PanicInfo) -> ! {
    exit(false)
}
