//! Task `measurer` of the scenario `modbus`: the task that has the I2C
//! bus, to which the sensor is wired.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::QUIT;
use dertos_qemu_tasks::modbus::measured;
use dertos_user::{Received, receive, reply, stop};

dertos_user::task!(main);

// TESTS: REQ-MOD-002
/// Measures whenever it is asked, until it is told to stop.
fn main() -> ! {
    loop {
        let Received::Message { from, message } = receive() else {
            stop()
        };
        if message == QUIT {
            stop()
        }
        reply(from, measured());
    }
}
