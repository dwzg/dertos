//! Task `driver` of the scenario `timer`: the most urgent task, which has
//! the timer.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::check;
use dertos_qemu_tasks::timer::ELAPSED;
use dertos_qemu_timer::{LINE, acknowledge, start};
use dertos_user::{Received, enable, receive, stop};

dertos_user::task!(main);

// TESTS: REQ-IRQ-001
// TESTS: REQ-IRQ-003
// TESTS: REQ-SLP-001
/// Waits for the timer twice: 5.5 ms, in which nothing runs, and 10 ms, in
/// the second half of which `worker` does. The half keeps the time that is
/// printed the same from run to run.
fn main() -> ! {
    for microseconds in [5_500, 10_000] {
        start(microseconds);
        check(matches!(receive(), Received::Notifications(ELAPSED)));
        acknowledge();
        enable(LINE);
    }
    stop()
}
