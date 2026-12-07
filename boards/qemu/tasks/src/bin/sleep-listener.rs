//! Task `listener` of the scenario `sleep`: has the UART, which it never uses.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::check;
use dertos_qemu_tasks::sleep::DONE;
use dertos_user::{Received, receive, stop};

dertos_user::task!(main);

// TESTS: REQ-SLP-001
// TESTS: REQ-SLP-004
// TESTS: REQ-CFG-011
/// Waits until the sampler tells it to stop. Meanwhile the machine sleeps
/// no deeper than its first sleep state, in which the UART works.
fn main() -> ! {
    check(matches!(receive(), Received::Notifications(DONE)));
    stop()
}
