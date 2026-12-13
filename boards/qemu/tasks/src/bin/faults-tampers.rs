//! Task `tampers` of the scenario `faults`.

#![no_std]
#![no_main]
#![allow(unsafe_code, reason = "The forbidden operation itself")]

use dertos_qemu_tasks::survived;

dertos_user::task!(main);

// TESTS: REQ-FLT-001
// TESTS: REQ-FLT-002
// TESTS: REQ-PORT-001
// TESTS: REQ-PORT-002
/// Tries to switch off the kernel's timer, which only the kernel may touch.
fn main() -> ! {
    // SAFETY: none is needed, because the processor refuses the operation
    // in a task; if it did not, the scenario would fail.
    unsafe {
        #[cfg(target_arch = "arm")]
        core::ptr::write_volatile(0xE000_E010 as *mut u32, 0);
        #[cfg(target_arch = "riscv32")]
        core::arch::asm!("csrw mie, zero");
    }
    survived()
}
