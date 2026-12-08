//! Task `reads` of the scenario `isolation`.

#![no_std]
#![no_main]
#![allow(unsafe_code, reason = "The forbidden access itself")]

use core::hint::black_box;
use core::ptr;

use dertos_qemu_tasks::survived;

dertos_user::task!(main);

/// The size of the task's stack, as its system describes it. A stack lies
/// at a multiple of its size.
const STACK: usize = 1024;

// TESTS: REQ-MPU-005
// TESTS: REQ-PORT-001
// TESTS: REQ-PORT-002
/// Reads the first word above its own stack, which belongs to the task
/// before it. A region that is a little too large would let it.
fn main() -> ! {
    let here = 0u32;
    let above = (ptr::from_ref(&here).addr() | (STACK - 1)).wrapping_add(1) as *const u32;
    // SAFETY: none is needed, because the processor refuses the access; if
    // it did not, the scenario would fail.
    black_box(unsafe { ptr::read_volatile(above) });
    survived()
}
