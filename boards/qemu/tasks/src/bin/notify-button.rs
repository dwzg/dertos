//! Task `button` of the scenario `notify`: may notify the collector.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::notify::COLLECTOR;
use dertos_qemu_tasks::sleep_until_ms;
use dertos_user::{notify, stop};

dertos_user::task!(main);

// TESTS: REQ-NTF-001
fn main() -> ! {
    // The collector sleeps, and has a notification of another task
    // already: this one is kept with it.
    notify(COLLECTOR, 0b100);
    sleep_until_ms(20);
    // Now it waits for a message: it gets this at once, and stops over it.
    notify(COLLECTOR, 0b100);
    // A notification for a task that has stopped is lost, and does no
    // harm.
    notify(COLLECTOR, 0b100);
    stop()
}
