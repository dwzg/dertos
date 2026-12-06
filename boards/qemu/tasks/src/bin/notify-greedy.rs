//! Task `greedy` of the scenario `notify`.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::notify::COLLECTOR;
use dertos_qemu_tasks::survived;
use dertos_user::notify;

dertos_user::task!(main);

// TESTS: REQ-NTF-001
/// Sets the notification that it may set for the collector together with
/// one that it may not, and is stopped. The collector sees neither.
fn main() -> ! {
    notify(COLLECTOR, 0b1001);
    survived()
}
