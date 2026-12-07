//! Task `watch` of the scenario `supervisor`: the supervisor, and the most
//! urgent and most critical task.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::supervisor::{FLAKY, FLAKY_FAULTED, STEADY};
use dertos_qemu_tasks::{check, sleep_until_ms};
use dertos_user::{Received, receive, restart, stop};

dertos_user::task!(main);

// TESTS: REQ-SUP-001
// TESTS: REQ-SUP-002
// TESTS: REQ-SUP-003
fn main() -> ! {
    // It waits, and is told when `flaky` has faulted.
    check(matches!(receive(), Received::Notifications(FLAKY_FAULTED)));
    // A task that has not faulted is left alone.
    restart(STEADY);
    sleep_until_ms(20);
    restart(FLAKY);
    // `flaky` faults again. This time the supervisor gives up: it stops,
    // which is a fault of its own, and that means the safe state.
    check(matches!(receive(), Received::Notifications(FLAKY_FAULTED)));
    stop()
}
