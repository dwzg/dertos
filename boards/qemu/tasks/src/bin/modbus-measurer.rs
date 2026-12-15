//! Task `measurer` of the scenario `modbus`: the task that has the I2C
//! bus, to which the sensor is wired.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_i2c::{read, write};
use dertos_qemu_sht45::{ADDRESS, MEASURE, reading};
use dertos_qemu_tasks::QUIT;
use dertos_user::{Message, Received, receive, reply, stop};

dertos_user::task!(main);

/// How often the sensor is asked for what it measured before it counts as
/// failed. It does not answer while it measures, for up to 9 ms, and a
/// read that it does not answer takes a tenth of a millisecond.
const TRIES: u32 = 1000;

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

/// 1, the temperature and the humidity, in hundredths; or nothing, when the
/// sensor gave no measurement.
fn measured() -> Message {
    let mut answer = [0; 6];
    if write(ADDRESS, &[MEASURE]).is_ok() {
        for _ in 0..TRIES {
            if read(ADDRESS, &mut answer).is_ok() {
                let Some(reading) = reading(answer) else {
                    break;
                };
                let temperature = u32::from_le_bytes(reading.temperature.to_le_bytes());
                return [1, temperature, reading.humidity, 0];
            }
        }
    }
    [0; 4]
}
