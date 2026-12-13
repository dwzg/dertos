//! Task `judge` of the system that the scenario `update` installs: the
//! one task of the new release.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::print;
use dertos_qemu_tasks::update::SENT;
use dertos_qemu_update::{good, starts, trial, want};
use dertos_user::stop;

dertos_user::task!(main);

/// The version of this system.
const VERSION: u32 = 2;

// TESTS: REQ-BOOT-005
// TESTS: REQ-BOOT-006
// TESTS: REQ-UPD-001
// TESTS: REQ-UPD-002
// TESTS: REQ-UPD-003
// TESTS: REQ-UPD-004
/// On its first trial it says nothing, as a system that does not run well
/// enough to say so. On its second it says that it runs well. Once it is
/// settled on, it asks for the old system once, which must not start.
fn main() -> ! {
    // This system counts its own starts: two on trial come before the
    // first as the system that is settled on.
    match (trial() == VERSION, starts()) {
        (true, 0) => print("version 2 on trial\nsays nothing\n", SENT),
        (true, _) => {
            print("version 2 on trial\nruns well\n", SENT);
            good(VERSION);
        }
        (false, 2) => {
            print("version 2\nasks for version 1\n", SENT);
            want(1);
        }
        (false, _) => print("version 2\n", SENT),
    }
    stop()
}
