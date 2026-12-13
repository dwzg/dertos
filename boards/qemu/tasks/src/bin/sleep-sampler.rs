//! Task `sampler` of the scenario `sleep`: the least urgent task, which
//! sleeps and tells the other two to stop.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::sleep::{DONE, GUARD, LISTENER};
use dertos_qemu_tasks::sleep_until_ms;
use dertos_user::{notify, stop};

dertos_user::task!(main);

// TESTS: REQ-SLP-001
// TESTS: REQ-SLP-002
// TESTS: REQ-SLP-004
// TESTS: REQ-SLP-005
/// Sleeps three times for ten milliseconds. The first time both other
/// tasks wait for a message, the second time only the listener does, and
/// the third time nobody.
fn main() -> ! {
    sleep_until_ms(10);
    notify(GUARD, DONE);
    sleep_until_ms(20);
    notify(LISTENER, DONE);
    sleep_until_ms(30);
    stop()
}
