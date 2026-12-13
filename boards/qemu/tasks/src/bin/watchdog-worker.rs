//! Task `worker` of the scenario `watchdog`: shows a sign of life ten
//! times, and then hangs.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::sleep_until_ms;
use dertos_qemu_tasks::watchdog::{ALIVE, FEEDER, PERIOD};
use dertos_user::notify;

dertos_user::task!(main);

// TESTS: REQ-WDG-001
#[expect(clippy::empty_loop, reason = "the task hangs on purpose")]
fn main() -> ! {
    for round in 1..11 {
        sleep_until_ms(PERIOD.saturating_mul(round));
        notify(FEEDER, ALIVE);
    }
    // Runs on without end, and never asks the kernel for anything again.
    // Only the watchdog ends this: the chip is reset, and the debug probe
    // says so.
    loop {}
}
