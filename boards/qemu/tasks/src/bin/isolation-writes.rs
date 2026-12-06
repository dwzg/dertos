//! Task `writes` of the scenario `isolation`.

#![no_std]
#![no_main]
#![allow(unsafe_code, reason = "The forbidden access itself")]

use core::ptr;

use dertos_qemu_tasks::survived;

dertos_user::task!(main);

/// Writes to the kernel's memory: 64 KiB below its own stack, which
/// nothing uses.
fn main() -> ! {
    let here = 0u32;
    let kernel = (ptr::from_ref(&here).addr().wrapping_sub(0x1_0000) & !3) as *mut u32;
    // SAFETY: none is needed, because the processor refuses the access; if
    // it did not, the scenario would fail.
    unsafe { ptr::write_volatile(kernel, 0) };
    survived()
}
