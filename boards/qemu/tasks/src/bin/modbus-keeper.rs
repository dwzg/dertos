//! Task `keeper` of the scenario `modbus`: the task that has the device's
//! key, and makes the tags of what the slave answers.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

dertos_user::task!(main);

// TESTS: REQ-MOD-002
fn main() -> ! {
    dertos_qemu_tasks::keep()
}
