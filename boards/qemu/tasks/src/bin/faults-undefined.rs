//! Task `undefined` of the scenario `faults`.

#![no_std]
#![no_main]
#![allow(unsafe_code, reason = "The forbidden instruction itself")]

use core::arch::asm;

use dertos_qemu_tasks::survived;

dertos_user::task!(main);

/// Executes an instruction that does not exist.
fn main() -> ! {
    // SAFETY: the instruction traps and the task does not continue.
    unsafe {
        #[cfg(target_arch = "arm")]
        asm!("udf #0");
        #[cfg(target_arch = "riscv32")]
        asm!("unimp");
    }
    survived()
}
