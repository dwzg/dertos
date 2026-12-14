//! Task `feeder` of the scenario `window`: feeds the watchdog as in the
//! scenario `watchdog`, the third time too early.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

dertos_user::task!(main);

/// How long the task waits for the reset: some seven milliseconds, of
/// the hundred after which the watchdog would reset the chip anyway.
const SOON: u32 = 400_000;

// TESTS: REQ-WDG-001
fn main() -> ! {
    dertos_qemu_tasks::watchdog::feed(3);
    // The reset comes within a millisecond. The task computes meanwhile: a
    // call of the kernel would print a line, sometimes before the reset and
    // sometimes not.
    for _ in 0..SOON {
        core::hint::spin_loop();
    }
    dertos_user::stop()
}
