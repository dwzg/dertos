//! Task `slow` of the scenario `schedule`: the less urgent periodic task,
//! and the one with variables.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use core::sync::atomic::{AtomicU32, Ordering::Relaxed};

use dertos_qemu_tasks::sleep_until_ms;
use dertos_user::stop;

dertos_user::task!(main);

/// How many periods are left. A variable with a first value: the start-up
/// code has copied it from the flash.
static LEFT: AtomicU32 = AtomicU32::new(2);

/// How many periods have passed. A variable without a first value: the
/// start-up code has set it to zero.
static PASSED: AtomicU32 = AtomicU32::new(0);

// TESTS: REQ-TSK-002
/// Every 25 ms, twice. With variables that were not set up it would run
/// another number of periods, which shows up in the output.
fn main() -> ! {
    while LEFT.load(Relaxed) > 0 {
        LEFT.store(LEFT.load(Relaxed).saturating_sub(1), Relaxed);
        let round = PASSED.load(Relaxed).saturating_add(1);
        PASSED.store(round, Relaxed);
        sleep_until_ms(u64::from(round).saturating_mul(25));
    }
    stop()
}
