//! Scenario, on the device only: the reference application (ADR 0049), a
//! sensor node that measures, answers a master of Modbus RTU, and watches
//! itself.
//!
//! `measurer` measures twice a second and gives `feeder` a sign of life;
//! `feeder` feeds the watchdog while those come and the watchdog's
//! oscillator agrees with the kernel's clock; `guard` waits for the supply
//! to fall; `slave` answers the master, which `cargo xtask board` is, with
//! the last measurement, the number of the start and the tag that `keeper`
//! makes. After the master's frames the slave tells `measurer` and `keeper`
//! to stop, and the feeder, finding no sign of life, brings the system to
//! its safe state. When the master sends depends on the computer, so the
//! order of the kernel entries differs from run to run: only which tasks
//! ran, how deep the device slept and how the system ended are compared.
//! The tasks are the programs `node-*` in `tasks/`.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call"
)]

dertos_board_qemu::scenario!("node");
