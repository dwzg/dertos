//! Task `steady` of the scenario `supervisor`.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::periodic;

dertos_user::task!(main);

/// Never faults, and would run again long after the system has stopped.
fn main() -> ! {
    periodic(15, 100)
}
