//! DeRTOS task-side library.
//!
//! A task is a program of its own, linked with `task.x` into the memory
//! that the description of the system gives it. This crate is what such a
//! program starts through and talks to the kernel with:
//!
//! ```ignore
//! #![no_std]
//! #![no_main]
//! #![forbid(unsafe_code)]
//!
//! dertos_user::task!(main);
//!
//! fn main() -> ! {
//!     loop {
//!         dertos_user::sleep_until(wake_at);
//!     }
//! }
//! ```
//!
//! The kernel starts a task at the first address of its code, where the
//! linker script puts the start-up code below. That code sets up the
//! task's variables and calls the function that [`task!`] names.

#![no_std]
#![allow(
    unsafe_code,
    reason = "A system call is a trap instruction, which needs inline assembly"
)]
#![cfg(any(target_arch = "arm", target_arch = "riscv32"))]

use core::arch::asm;
use core::panic::PanicInfo;

use dertos_core::kernel::SYS_SLEEP_UNTIL;

/// Declares the function that the task runs: one that takes nothing and
/// never returns.
///
/// The name it is given to the start-up code under needs an unsafe
/// attribute. It is written here so that a task can forbid unsafe code.
#[macro_export]
macro_rules! task {
    ($main:path) => {
        #[unsafe(no_mangle)]
        extern "C" fn dertos_task_main() -> ! {
            $main()
        }
    };
}

/// Sleeps until kernel time reaches `wake_at` ticks. Returns at once if that
/// time has already passed.
pub fn sleep_until(wake_at: u64) {
    syscall(SYS_SLEEP_UNTIL, wake_at);
}

/// Stops the calling task for good, by making a system call that does not
/// exist: the kernel stops the task as faulted.
pub fn stop() -> ! {
    loop {
        syscall(u32::MAX, 0);
    }
}

/// Makes system call `number` with `argument`.
///
/// This is safe to call with any values: the kernel validates everything,
/// and an unknown number stops the calling task as faulted.
pub fn syscall(number: u32, argument: u64) {
    let (low, high) = (argument as u32, (argument >> 32) as u32);
    // SAFETY: the instruction traps into the kernel, which reads the number
    // and the two halves of the argument from three registers and restores
    // every register before the task continues. On Cortex-M these are
    // registers that the kernel saves in its own memory, so that it need
    // not read the task's stack.
    unsafe {
        #[cfg(target_arch = "arm")]
        asm!("svc 0", in("r4") number, in("r5") low, in("r8") high, options(nostack));
        #[cfg(target_arch = "riscv32")]
        asm!("ecall", in("a0") number, in("a1") low, in("a2") high, options(nostack));
    }
}

/// A task that panics stops, and no other task is affected.
#[panic_handler]
fn panic(_: &PanicInfo) -> ! {
    stop()
}

// IMPLEMENTS: REQ-TSK-002
/// The start-up code of a task. The kernel starts the task here, on its own
/// stack and with no access to anything but its own regions.
///
/// The linker script provides `__sbss`, `__ebss`, `__sdata`, `__edata` and
/// `__sidata`. The task provides `dertos_task_main`, through `task!`. That
/// function never returns. It is jumped to, not called: if it returns all
/// the same, it returns to the address that the kernel started the task
/// with, which faults.
mod start {
    #[cfg(target_arch = "arm")]
    core::arch::global_asm!(
        r#"
    .syntax unified

    .section .text.dertos_task_start, "ax", %progbits
    .global dertos_task_start
    .type dertos_task_start, %function
    .thumb_func
dertos_task_start:
    @ Zero .bss.
    ldr r0, =__sbss
    ldr r1, =__ebss
    movs r2, #0
1:  cmp r0, r1
    bhs 2f
    str r2, [r0], #4
    b 1b
    @ Copy .data from flash.
2:  ldr r0, =__sdata
    ldr r1, =__edata
    ldr r2, =__sidata
3:  cmp r0, r1
    bhs 4f
    ldr r3, [r2], #4
    str r3, [r0], #4
    b 3b
4:  b dertos_task_main
    "#
    );

    #[cfg(target_arch = "riscv32")]
    core::arch::global_asm!(
        r#"
    .section .text.dertos_task_start, "ax", @progbits
    .global dertos_task_start
dertos_task_start:
    # Zero .bss.
    la t0, __sbss
    la t1, __ebss
1:  bgeu t0, t1, 2f
    sw zero, 0(t0)
    addi t0, t0, 4
    j 1b
    # Copy .data from flash.
2:  la t0, __sdata
    la t1, __edata
    la t2, __sidata
3:  bgeu t0, t1, 4f
    lw t3, 0(t2)
    sw t3, 0(t0)
    addi t0, t0, 4
    addi t2, t2, 4
    j 3b
4:  tail dertos_task_main
    "#
    );
}
