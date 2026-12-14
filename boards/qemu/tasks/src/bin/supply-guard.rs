//! Task `guard` of the scenario `supply`: stops when the supply falls,
//! which means the safe state of the system.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_supply::pretend;
use dertos_qemu_tasks::supply::LOW;
use dertos_qemu_tasks::{receive_until_ms, sleep_until_ms, survived};
use dertos_user::{Received, stop};

dertos_user::task!(main);

// TESTS: REQ-PWR-001
fn main() -> ! {
    sleep_until_ms(15);
    pretend();
    match receive_until_ms(100) {
        Some(Received::Notifications(LOW)) => stop(),
        _ => survived(),
    }
}
