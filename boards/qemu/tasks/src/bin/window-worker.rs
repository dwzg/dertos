//! Task `worker` of the scenario `window`: shows a sign of life too soon
//! after the one before.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::sleep_until_ms;
use dertos_qemu_tasks::watchdog::ALIVE;
use dertos_qemu_tasks::window::FEEDER;
use dertos_user::{notify, stop};

dertos_user::task!(main);

// TESTS: REQ-WDG-001
fn main() -> ! {
    // The third sign comes five milliseconds after the second, and the
    // watchdog, fed then, resets the chip. If it did not, the fourth would
    // come in time, `feeder` would then wait in vain and stop, and the
    // system would end.
    for due in [20, 40, 45, 60] {
        sleep_until_ms(due);
        notify(FEEDER, ALIVE);
    }
    stop()
}
