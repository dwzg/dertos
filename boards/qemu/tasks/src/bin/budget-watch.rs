//! Task `watch` of the scenario `budget`: the supervisor of `hog`, and the
//! most urgent task.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::budget::{HOG, HOG_FAULTED};
use dertos_qemu_tasks::check;
use dertos_user::{Received, receive, restart, stop};

dertos_user::task!(main);

// TESTS: REQ-BUD-002
// TESTS: REQ-BUD-004
fn main() -> ! {
    // It waits, and is told when `hog` has used its budget up.
    check(matches!(receive(), Received::Notifications(HOG_FAULTED)));
    // Restarted at once, `hog` has nothing left: it starts when its period
    // is over, and is stopped again when it has used the next budget up.
    restart(HOG);
    check(matches!(receive(), Received::Notifications(HOG_FAULTED)));
    // This time it stays stopped.
    stop()
}
