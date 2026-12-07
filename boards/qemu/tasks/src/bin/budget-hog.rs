//! Task `hog` of the scenario `budget`.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

dertos_user::task!(main);

// TESTS: REQ-BUD-002
// TESTS: REQ-BUD-003
/// Never gives up the processor, and never calls the kernel.
fn main() -> ! {
    loop {
        core::hint::spin_loop();
    }
}
