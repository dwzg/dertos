//! Task `installer` of the scenario `update`: the one task of the old
//! release.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::print;
use dertos_qemu_tasks::update::SENT;
use dertos_qemu_update::{install, want};
use dertos_user::stop;

dertos_user::task!(main);

// TESTS: REQ-BOOT-005
// TESTS: REQ-UPD-004
/// Installs the system that was received, as often as it runs: the list
/// of its images is written last, and before it is there the second place
/// holds no system. Then asks the first stage to try it.
fn main() -> ! {
    print("version 1\n", SENT);
    install();
    want(2);
    print("asks for version 2\n", SENT);
    stop()
}
