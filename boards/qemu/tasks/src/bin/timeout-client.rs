//! Task `client` of the scenario `timeout`: the least urgent task, which
//! sends `monitor` a message while that waits for one until a time.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::timeout::MONITOR;
use dertos_qemu_tasks::{answer, check, sleep_until_ms};
use dertos_user::{send, stop};

dertos_user::task!(main);

// TESTS: REQ-IPC-006
fn main() -> ! {
    sleep_until_ms(15);
    let message = [1, 2, 3, 4];
    check(send(MONITOR, message) == Some(answer(message, 1)));
    stop()
}
