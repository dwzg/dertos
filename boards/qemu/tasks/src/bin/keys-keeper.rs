//! Task `keeper` of the scenario `keys`: the task that has the device's key.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

dertos_user::task!(main);

// TESTS: REQ-KEY-001
/// Makes the key in its page ready, then answers every message with its
/// tag.
fn main() -> ! {
    dertos_qemu_tasks::keep()
}
