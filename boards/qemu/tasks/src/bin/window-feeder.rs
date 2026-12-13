//! Task `feeder` of the scenario `window`: the same as in the scenario
//! `watchdog`.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

dertos_user::task!(main);

// TESTS: REQ-WDG-001
fn main() -> ! {
    dertos_qemu_tasks::watchdog::feeder()
}
