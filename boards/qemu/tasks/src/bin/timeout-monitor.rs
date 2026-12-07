//! Task `monitor` of the scenario `timeout`: the most urgent task.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::timeout::{BEAT, CLIENT};
use dertos_qemu_tasks::{answer, check, receive_until_ms};
use dertos_user::{Received, reply, stop};

dertos_user::task!(main);

// TESTS: REQ-IPC-006
// TESTS: REQ-IPC-007
fn main() -> ! {
    // The sign of life of `sensor` is due at two, five and eight
    // milliseconds, and each time it comes a millisecond before the time
    // that this task waits until.
    for due in [3, 6, 9] {
        check(matches!(
            receive_until_ms(due),
            Some(Received::Notifications(BEAT))
        ));
    }
    // The fourth does not come: this task runs again at its time, and
    // knows that `sensor` is silent.
    check(receive_until_ms(12).is_none());
    // A message is waited for in the same way, and comes in time.
    match receive_until_ms(20) {
        Some(Received::Message {
            from: CLIENT,
            message,
        }) => reply(CLIENT, answer(message, 1)),
        _ => check(false),
    }
    // Until a time that has passed, a task does not wait.
    check(receive_until_ms(0).is_none());
    stop()
}
