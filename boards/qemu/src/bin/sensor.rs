//! Scenario, on the device only: a task reads a temperature and humidity
//! sensor on the I2C bus.
//!
//! `measurer` has the bus. It finds that no device answers at the address
//! next to the sensor's, reads the sensor's serial number, and then
//! measures five times, a tenth of a second apart, sleeping while the
//! sensor measures. Every answer must have its checksums right and a
//! temperature at which the sensor works (ADR 0035). What it measured is
//! not printed: it differs from one run to the next. The task is the
//! program `sensor-measurer` in `tasks/`.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call"
)]

dertos_board_qemu::scenario!("sensor");
