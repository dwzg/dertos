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

use core::arch::{asm, naked_asm};

use dertos_board_qemu::{Context, System, TICKS_PER_MS, stop};
use dertos_user::sleep_until;

// The tables of `systems/faults.toml`: `TASKS`, `REGIONS` and `ENTRIES`.
include!(concat!(env!("OUT_DIR"), "/faults/system.rs"));

static SYSTEM: System<{ TASKS.len() }> = System::new();

#[unsafe(no_mangle)]
extern "C" fn dertos_init() {
    // SAFETY: the reset code calls this once, before the first trap, and
    // the tables are the ones generated for this image.
    unsafe { SYSTEM.init(&TASKS, &REGIONS, ENTRIES) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn dertos_trap(code: u32, context: *mut Context) -> u32 {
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

/// Returns from its entry function, which a task must not do: the kernel
/// must stop it.
#[unsafe(naked)]
extern "C" fn returns() -> ! {
    #[cfg(target_arch = "arm")]
    naked_asm!("bx lr");
    #[cfg(target_arch = "riscv32")]
    naked_asm!("ret");
}

// TESTS: REQ-CTX-002
/// Makes a system call with its stack pointer in memory that is not its
/// stack: here, the middle of the kernel's, which nothing uses. It does not
/// touch that memory itself, so it is the system call that must stop it.
extern "C" fn strays() -> ! {
    let elsewhere = REGIONS[0].base + REGIONS[0].size / 2;
    // SAFETY: none is needed, because the kernel stops a task that traps
    // with its stack pointer outside its stack; if it did not, the task
    // would go on with the stack pointer it had, and the scenario fail.
    unsafe {
        #[cfg(target_arch = "arm")]
        asm!(
            "mov {own}, sp", "mov sp, {elsewhere}", "svc 0", "mov sp, {own}",
            own = out(reg) _, elsewhere = in(reg) elsewhere,
            in("r0") 0, in("r1") 0, in("r2") 0,
        );
        #[cfg(target_arch = "riscv32")]
        asm!(
            "mv {own}, sp", "mv sp, {elsewhere}", "ecall", "mv sp, {own}",
            own = out(reg) _, elsewhere = in(reg) elsewhere,
            in("a0") 0, in("a1") 0, in("a2") 0,
        );
    }
    survived()
}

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
