//! Task `keeper` of the scenario `keys`: the task that has the device's key.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_core::hmac::keyed;
use dertos_qemu_keys::{key, tag};
use dertos_qemu_tasks::QUIT;
use dertos_user::{Received, receive, reply, stop};

dertos_user::task!(main);

// TESTS: REQ-KEY-001
/// Makes the key in its page ready, then answers each message with its tag
/// until one tells it to stop.
fn main() -> ! {
    let key = keyed(&key());
    loop {
        // No task may notify this one.
        let Received::Message { from, message } = receive() else {
            stop()
        };
        if message == QUIT {
            stop()
        }
        reply(from, tag(&key, from, message));
    }
}
