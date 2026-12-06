//! Task `strays` of the scenario `faults`.

#![no_std]
#![no_main]
#![allow(unsafe_code, reason = "The forbidden stack pointer itself")]

use core::arch::asm;
use core::ptr;

use dertos_qemu_tasks::survived;

dertos_user::task!(main);

// TESTS: REQ-CTX-002
/// Makes a system call with its stack pointer in memory that is not its
/// stack: 64 KiB below it, which is the kernel's and which nothing uses.
/// It does not touch that memory itself, so it is the system call that
/// must stop it.
fn main() -> ! {
    let here = 0u32;
    let elsewhere = ptr::from_ref(&here).addr().wrapping_sub(0x1_0000) & !0xF;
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
