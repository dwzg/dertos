//! Task `snoops` of the scenario `isolation`.

#![no_std]
#![no_main]
#![allow(unsafe_code, reason = "The forbidden access itself")]

use core::hint::black_box;
use core::ptr;

use dertos_qemu_tasks::survived;

dertos_user::task!(main);

/// The size of the task's code, as its system describes it. Code lies at a
/// multiple of its size.
const CODE: usize = 4096;

// TESTS: REQ-MPU-005
// TESTS: REQ-TSK-001
/// Reads the word below its own code: flash that belongs to the kernel. A
/// task that could read all of the flash would read the kernel's code, the
/// code of every other task, and whatever else is kept there.
fn main() -> ! {
    let own = (main as fn() -> ! as usize) & !(CODE - 1);
    let below = own.wrapping_sub(4) as *const u32;
    // SAFETY: none is needed, because the processor refuses the access; if
    // it did not, the scenario would fail.
    black_box(unsafe { ptr::read_volatile(below) });
    survived()
}
