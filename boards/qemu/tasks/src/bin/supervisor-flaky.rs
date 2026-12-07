//! Task `flaky` of the scenario `supervisor`.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use core::sync::atomic::{AtomicU32, Ordering::Relaxed};

use dertos_qemu_tasks::{check, sleep_until_ms};
use dertos_user::stop;

dertos_user::task!(main);

/// Two variables, one with a value to start with and one without.
static SET: AtomicU32 = AtomicU32::new(7);
static CLEAR: AtomicU32 = AtomicU32::new(0);

// TESTS: REQ-SUP-003
// TESTS: REQ-TSK-002
/// Finds its variables as a task finds them that starts for the first
/// time, changes them, and faults once ten milliseconds have passed: at
/// once, when it has been restarted after that.
fn main() -> ! {
    check(SET.load(Relaxed) == 7 && CLEAR.load(Relaxed) == 0);
    SET.store(1, Relaxed);
    CLEAR.store(1, Relaxed);
    sleep_until_ms(10);
    stop()
}
