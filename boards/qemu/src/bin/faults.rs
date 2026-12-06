//! Scenario: tasks that misbehave.
//!
//! Three tasks each do something a task must not do. Each must be stopped
//! at that point, and only it: a fourth task carries on as if nothing had
//! happened. A misbehaving task that is not stopped sleeps and wakes again,
//! which shows up in the output.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call, and the forbidden operations themselves"
)]
#![allow(
    clippy::arithmetic_side_effects,
    reason = "Overflow checks are on, so an overflow here fails the scenario"
)]

use core::arch::asm;

use dertos_board_qemu::{Entry, System, TICKS_PER_MS, stop};
use dertos_user::sleep_until;

static SYSTEM: System<4> = System::new();

#[unsafe(no_mangle)]
extern "C" fn dertos_init() {
    // SAFETY: a function that returns is given to the kernel as one that
    // does not. That is the misbehaviour under test: the kernel must stop
    // the task when it returns.
    let returns = unsafe { core::mem::transmute::<extern "C" fn(), Entry>(returns) };
    // SAFETY: the reset code calls this once, before the first trap.
    unsafe { SYSTEM.init([tampers, undefined, returns, survivor]) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn dertos_trap(code: u32, context: *mut u32) -> *mut u32 {
    // SAFETY: only the trap handler calls this, with what `trap` requires.
    unsafe { SYSTEM.trap(code, context) }
}

// TESTS: REQ-FLT-001
// TESTS: REQ-FLT-002
// TESTS: REQ-PORT-001
/// Tries to switch off the kernel's timer, which only the kernel may touch.
extern "C" fn tampers() -> ! {
    // SAFETY: none is needed, because the processor refuses the operation
    // in a task; if it did not, the scenario would fail.
    unsafe {
        #[cfg(target_arch = "arm")]
        (0xE000_E010 as *mut u32).write_volatile(0);
        #[cfg(target_arch = "riscv32")]
        asm!("csrw mie, zero");
    }
    survived()
}

/// Executes an instruction that does not exist.
extern "C" fn undefined() -> ! {
    // SAFETY: the instruction traps and the task does not continue.
    unsafe {
        #[cfg(target_arch = "arm")]
        asm!("udf #0");
        #[cfg(target_arch = "riscv32")]
        asm!("unimp");
    }
    survived()
}

/// Returns from its entry function.
extern "C" fn returns() {}

/// Does nothing wrong: sleeps twice and stops.
extern "C" fn survivor() -> ! {
    sleep_until(10 * TICKS_PER_MS);
    sleep_until(20 * TICKS_PER_MS);
    stop()
}

/// What a misbehaving task does if nothing stopped it.
fn survived() -> ! {
    sleep_until(1000 * TICKS_PER_MS);
    stop()
}
