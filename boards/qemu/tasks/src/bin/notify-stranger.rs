//! Task `stranger` of the scenario `notify`.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::notify::COLLECTOR;
use dertos_qemu_tasks::survived;
use dertos_user::notify;

dertos_user::task!(main);

// TESTS: REQ-NTF-001
/// Notifies the collector, which its system does not let it notify, and
/// is stopped. The collector never sees the notification.
fn main() -> ! {
    notify(COLLECTOR, 0b001);
    survived()
}
