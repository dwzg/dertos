//! Task `sensor` of the scenario `timeout`: gives a sign of life three
//! times, and then no more.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::sleep_until_ms;
use dertos_qemu_tasks::timeout::{BEAT, MONITOR};
use dertos_user::{notify, stop};

dertos_user::task!(main);

// TESTS: REQ-IPC-006
fn main() -> ! {
    for due in [2, 5, 8] {
        sleep_until_ms(due);
        notify(MONITOR, BEAT);
    }
    stop()
}
