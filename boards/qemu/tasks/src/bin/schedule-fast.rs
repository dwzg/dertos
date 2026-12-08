//! Task `fast` of the scenario `schedule`: the most urgent task.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::periodic;

dertos_user::task!(main);

// TESTS: REQ-SHL-001
// TESTS: REQ-CLK-001
// TESTS: REQ-PORT-001
// TESTS: REQ-PORT-002
/// Every 10 ms, three times.
fn main() -> ! {
    periodic(10, 3)
}
