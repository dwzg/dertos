//! Task `feeder` of the scenario `watchdog`: has the watchdog, and feeds
//! it while `worker` shows signs of life in time.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

dertos_user::task!(main);

// TESTS: REQ-WDG-001
fn main() -> ! {
    dertos_qemu_tasks::watchdog::feed(usize::MAX);
    dertos_user::stop()
}
