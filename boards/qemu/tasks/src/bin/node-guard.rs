//! Task `guard` of the reference application, the scenario `node`: stops
//! when the supply falls, which means the safe state of the system.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_user::{receive, stop};

dertos_user::task!(main);

// IMPLEMENTS: REQ-APP-001
/// Nothing sends to this task, and only the supply monitor notifies it:
/// whatever comes is that the supply has fallen.
fn main() -> ! {
    let _fallen = receive();
    stop()
}
