//! Task `guard` of the scenario `sleep`: the most urgent task, which allows half a
//! millisecond for waking the processor while it waits for a message.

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
/// Waits until the sampler tells it to stop. Meanwhile the machine does not
/// sleep: waking takes longer from each of its sleep states.
fn main() -> ! {
    check(matches!(receive(), Received::Notifications(DONE)));
    stop()
}
