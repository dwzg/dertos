//! Task `answers` of the scenario `ipc`.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::ipc::SERVER;
use dertos_qemu_tasks::survived;
use dertos_user::reply;

dertos_user::task!(main);

// TESTS: REQ-IPC-002
/// Answers the server, which does not wait for an answer of this task,
/// and is stopped.
fn main() -> ! {
    reply(SERVER, [9; 4]);
    survived()
}
