//! Task `ticker` of the scenario `check`: sleeps, so that the kernel is
//! entered for its checks and for nothing else in between.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::periodic;

dertos_user::task!(main);

// TESTS: REQ-CHK-001
// TESTS: REQ-CHK-002
// TESTS: REQ-CFG-014
/// Every 500 ms, six times: two rounds of checks and more.
fn main() -> ! {
    periodic(500, 6)
}
