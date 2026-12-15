//! Task `keeper` of the reference application, the scenario `node`: the
//! task that has the device's key, and makes the tags of what the slave
//! answers.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

dertos_user::task!(main);

// TESTS: REQ-APP-001
fn main() -> ! {
    dertos_qemu_tasks::keep()
}
