//! Task `second` of the scenario `ipc`: the less urgent of the two tasks
//! that may send to the server.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::ipc::SERVER;
use dertos_qemu_tasks::{QUIT, answer, check};
use dertos_user::{send, stop};

dertos_user::task!(main);

// TESTS: REQ-IPC-001
// TESTS: REQ-IPC-003
// TESTS: REQ-IPC-005
fn main() -> ! {
    // This message waits behind the one of the more urgent task.
    let second = [5, 6, 7, 8];
    check(send(SERVER, second) == Some(answer(second, 2)));
    // The server stops over this one: there is no answer, and this task
    // does not wait for one for ever.
    check(send(SERVER, QUIT).is_none());
    // After that a message fails at once.
    check(send(SERVER, second).is_none());
    stop()
}
