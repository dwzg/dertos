//! Task `stranger` of the scenario `ipc`.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::ipc::SERVER;
use dertos_qemu_tasks::survived;
use dertos_user::send;

dertos_user::task!(main);

// TESTS: REQ-IPC-001
/// Sends to the server, which its system does not let it send to, and is
/// stopped. The server never sees the message.
fn main() -> ! {
    send(SERVER, [9; 4]);
    survived()
}
