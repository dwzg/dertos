//! Task `client` of the scenario `ipc`: the more urgent of the two tasks
//! that may send to the server.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::ipc::SERVER;
use dertos_qemu_tasks::{answer, check, sleep_until_ms};
use dertos_user::{send, stop};

dertos_user::task!(main);

// TESTS: REQ-IPC-001
// TESTS: REQ-IPC-002
// TESTS: REQ-IPC-003
// TESTS: REQ-IPC-005
fn main() -> ! {
    // The server sleeps, so this message waits, and so does the one of
    // the less urgent task after it. This one is taken first.
    let first = [1, 2, 3, 4];
    check(send(SERVER, first) == Some(answer(first, 1)));
    // Now the server waits, and gets the third message at once.
    let third = [0x1111_1111, 0x2222_2222, 0x4444_4444, 0x8888_8888];
    check(send(SERVER, third) == Some(answer(third, 3)));
    // Meanwhile the server stops: a message to it fails.
    sleep_until_ms(20);
    check(send(SERVER, first).is_none());
    stop()
}
