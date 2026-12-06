//! Task `returns` of the scenario `faults`.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "A function that returns although its type says it never does"
)]

use core::arch::naked_asm;

// Linked for the start-up code and the panic handler.
use dertos_user as _;

/// Returns from its entry function, which a task must not do: the kernel
/// must stop it. This is the function that `dertos_user::task!` would
/// declare.
#[unsafe(no_mangle)]
#[unsafe(naked)]
extern "C" fn dertos_task_main() -> ! {
    #[cfg(target_arch = "arm")]
    naked_asm!("bx lr");
    #[cfg(target_arch = "riscv32")]
    naked_asm!("ret");
}
