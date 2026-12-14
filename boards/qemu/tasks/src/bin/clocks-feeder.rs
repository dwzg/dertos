//! Task `feeder` of the scenario `clocks`: feeds the watchdog as long as
//! the watchdog's oscillator and the kernel's clock agree.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_counter::count;
use dertos_qemu_tasks::clocks::agree;
use dertos_qemu_tasks::{sleep_until_ms, survived};
use dertos_user::stop;

dertos_user::task!(main);

// TESTS: REQ-WDG-002
/// Compares the two clocks every 100 ms by the kernel's. The last time it
/// wakes after 200 and takes them for 100, as if the kernel's clock ran at
/// half its rate.
fn main() -> ! {
    dertos_qemu_watchdog::start(1000, 0);
    dertos_qemu_counter::start();
    let mut last = count();
    for wakes_at in [100, 200, 300, 500] {
        sleep_until_ms(wakes_at);
        let now = count();
        if !agree(now.wrapping_sub(last), 100) {
            stop()
        }
        last = now;
        dertos_qemu_watchdog::feed();
    }
    survived()
}
