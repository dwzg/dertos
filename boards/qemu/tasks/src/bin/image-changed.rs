//! Task `changed` of the scenario `image`: the task that never runs.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_user::stop;

dertos_user::task!(main);

// TESTS: REQ-IMG-004
/// If it ran, the scenario would end as one in which every task has
/// stopped, and not with the halt that is expected.
fn main() -> ! {
    stop()
}
