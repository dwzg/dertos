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
// TESTS: REQ-BOOT-007
// TESTS: REQ-UPD-004
/// Asks the first stage to install the system that was received, as often
/// as it runs, and to try it: at the next start the first stage writes the
/// list of its images, the last of all that makes the system, and before
/// it is there the second place holds no system.
fn main() -> ! {
    print("version 1\n", SENT);
    install();
    want(2);
    print("asks for version 2\n", SENT);
    stop()
}
