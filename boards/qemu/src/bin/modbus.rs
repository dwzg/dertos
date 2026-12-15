//! Scenario, on the device only: a slave of Modbus RTU answers a master on
//! the serial line with what the sensor measures, and with a tag of it.
//!
//! `slave` has the UART that the debug probe passes on to the USB port, on
//! which `cargo xtask board` is the master; `measurer` has the I2C bus, to
//! which the sensor is wired; `keeper` has the device's key. The master
//! sends seven frames: two that ask for the registers and five that are
//! wrong in some way, and checks each answer and each silence (ADR 0048).
//! When the master sends depends on the computer it runs on, so the times
//! of the kernel entries are not compared, only their order. The tasks are
//! the programs `modbus-*` in `tasks/`.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call"
)]

dertos_board_qemu::scenario!("modbus");
