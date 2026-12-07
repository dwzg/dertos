//! Task `worker` of the scenario `budget`: the least urgent task.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::sleep_until_ms;
use dertos_user::stop;

dertos_user::task!(main);

// TESTS: REQ-BUD-002
// TESTS: REQ-BUD-005
/// Runs for the first time when `hog` has been stopped, after three
/// milliseconds. Is due again at twelve, while `hog` runs for the second
/// time, and runs at thirteen, when that is stopped. After that nothing
/// keeps it from running on time.
///
/// The period of `hog` begins a few microseconds after the start, when it
/// first runs. The times here keep clear of the moments at which that
/// decides how deep the machine sleeps.
fn main() -> ! {
    sleep_until_ms(6);
    sleep_until_ms(12);
    sleep_until_ms(20);
    stop()
}
