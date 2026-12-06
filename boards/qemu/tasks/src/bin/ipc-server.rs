//! Task `server` of the scenario `ipc`: the most urgent task.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::{QUIT, answer, sleep_until_ms};
use dertos_user::{receive, reply, stop};

dertos_user::task!(main);

// TESTS: REQ-IPC-001
// TESTS: REQ-IPC-002
// TESTS: REQ-IPC-005
/// Sleeps first, so that messages wait for it. Then answers each message
/// with one that says how many it has taken, until one tells it to stop.
fn main() -> ! {
    sleep_until_ms(10);
    let mut taken = 0u32;
    loop {
        let (from, message) = receive();
        if message == QUIT {
            stop()
        }
        taken = taken.wrapping_add(1);
        reply(from, answer(message, taken));
    }
}
