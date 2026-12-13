//! Task `measurer` of the scenario `sensor`: reads the SHT45 on the I2C
//! bus.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_i2c::{Error, read, write};
use dertos_qemu_sht45::{ADDRESS, MEASURE, MEASURING_MS, SERIAL, reading, serial};
use dertos_qemu_tasks::{check, sleep_until_ms};
use dertos_user::stop;

dertos_user::task!(main);

/// How often it measures, in milliseconds.
const PERIOD: u64 = 100;

// TESTS: REQ-SNS-001
fn main() -> ! {
    // Nothing is at the next address: the bus says that nobody answered.
    check(write(ADDRESS.wrapping_add(1), &[SERIAL]) == Err(Error::Unanswered));
    let mut answer = [0; 6];
    check(write(ADDRESS, &[SERIAL]).is_ok());
    sleep_until_ms(1);
    check(read(ADDRESS, &mut answer).is_ok() && serial(answer).is_some());
    for round in 1..6 {
        let begun = PERIOD.saturating_mul(round);
        sleep_until_ms(begun);
        check(write(ADDRESS, &[MEASURE]).is_ok());
        sleep_until_ms(begun.saturating_add(MEASURING_MS));
        check(read(ADDRESS, &mut answer).is_ok() && reading(answer).is_some());
    }
    stop()
}
