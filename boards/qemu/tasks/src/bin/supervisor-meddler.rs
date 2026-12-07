//! Task `meddler` of the scenario `supervisor`.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::supervisor::FLAKY;
use dertos_qemu_tasks::survived;
use dertos_user::restart;

dertos_user::task!(main);

// TESTS: REQ-SUP-002
/// Restarts a task that it is not the supervisor of, and is stopped.
fn main() -> ! {
    restart(FLAKY);
    survived()
}
