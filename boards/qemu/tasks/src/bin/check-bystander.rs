//! Task `bystander` of the scenario `check`: stops at once. From then on
//! nothing uses its image or the registers that the kernel keeps of it,
//! and only the check that goes round while the system runs looks at them.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_user::stop;

dertos_user::task!(main);

// TESTS: REQ-CHK-001
fn main() -> ! {
    stop()
}
