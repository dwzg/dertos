//! Task `measurer` of the reference application, the scenario `node`: the
//! task that has the I2C bus, to which the sensor is wired.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::node::{FEEDER, MEASURED, PERIOD};
use dertos_qemu_tasks::{QUIT, modbus::measured, receive_until_ms};
use dertos_user::{Received, notify, reply, stop};

dertos_user::task!(main);

// IMPLEMENTS: REQ-APP-001
/// Measures once in every period, and tells the feeder that it has, also
/// when the sensor gave no measurement. In between it answers whoever asks
/// with the last measurement, until it is told to stop.
fn main() -> ! {
    let mut last = [0; 4];
    let mut due = 0_u64;
    loop {
        match receive_until_ms(due) {
            Some(Received::Message { from, message }) => {
                if message == QUIT {
                    stop()
                }
                reply(from, last);
            }
            // No task may notify this one.
            Some(Received::Notifications(_)) => {}
            None => {
                last = measured();
                notify(FEEDER, MEASURED);
                due = due.saturating_add(u64::from(PERIOD));
            }
        }
    }
}
