//! DeRTOS task-side library.
//!
//! What code running in a task uses to talk to the kernel.

#![no_std]
#![allow(
    unsafe_code,
    reason = "A system call is a trap instruction, which needs inline assembly"
)]
#![cfg(any(target_arch = "arm", target_arch = "riscv32"))]

use core::arch::asm;

use dertos_core::kernel::SYS_SLEEP_UNTIL;

/// Sleeps until kernel time reaches `wake_at` ticks. Returns at once if that
/// time has already passed.
pub fn sleep_until(wake_at: u64) {
    syscall(SYS_SLEEP_UNTIL, wake_at);
}

/// Makes system call `number` with `argument`.
///
/// This is safe to call with any values: the kernel validates everything,
/// and an unknown number stops the calling task as faulted.
pub fn syscall(number: u32, argument: u64) {
    let (low, high) = (argument as u32, (argument >> 32) as u32);
    // SAFETY: the instruction traps into the kernel, which reads the number
    // and the two halves of the argument from the first three argument
    // registers and restores every register before the task continues.
    unsafe {
        #[cfg(target_arch = "arm")]
        asm!("svc 0", in("r0") number, in("r1") low, in("r2") high, options(nostack));
        #[cfg(target_arch = "riscv32")]
        asm!("ecall", in("a0") number, in("a1") low, in("a2") high, options(nostack));
    }
}
