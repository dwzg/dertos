//! Task `collector` of the scenario `notify`: the most urgent task.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::notify::SENSOR;
use dertos_qemu_tasks::{answer, check, sleep_until_ms};
use dertos_user::{Received, receive, reply, stop};

dertos_user::task!(main);

// TESTS: REQ-NTF-001
// TESTS: REQ-NTF-002
// TESTS: REQ-NTF-004
fn main() -> ! {
    // It waits for a message, and gets the first notification at once.
    check(matches!(receive(), Received::Notifications(0b001)));
    // While it sleeps, two tasks notify it, one sends it a message, and
    // two try to notify it that may not. None of this wakes it.
    sleep_until_ms(10);
    // The notifications come first, both at once, and no other with them.
    check(matches!(receive(), Received::Notifications(0b110)));
    // Then the message, which has waited.
    let Received::Message { from, message } = receive() else {
        stop()
    };
    check(from == SENSOR);
    reply(from, answer(message, 1));
    // Nothing is left: it waits again, until the last notification.
    check(matches!(receive(), Received::Notifications(0b100)));
    stop()
}
