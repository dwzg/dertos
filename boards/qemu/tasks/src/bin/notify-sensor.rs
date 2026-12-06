//! Task `sensor` of the scenario `notify`: may notify the collector
//! and send to it.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::notify::COLLECTOR;
use dertos_qemu_tasks::{answer, check};
use dertos_user::{notify, send, stop};

dertos_user::task!(main);

// TESTS: REQ-NTF-001
// TESTS: REQ-NTF-002
fn main() -> ! {
    // The collector waits for a message: it gets this at once, and runs.
    notify(COLLECTOR, 0b001);
    // Now it sleeps: this is kept for it, and nobody waits.
    notify(COLLECTOR, 0b010);
    // A message waits until the collector takes it, which it does after
    // the notifications.
    let message = [1, 2, 3, 4];
    check(send(COLLECTOR, message) == Some(answer(message, 1)));
    stop()
}
