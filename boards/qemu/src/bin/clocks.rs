//! Scenario, on the device only: a task compares the oscillator of the
//! watchdog with the kernel's clock, and the system goes to its safe state
//! when they do not agree.
//!
//! `feeder` has the chip's watchdog and a counter of its oscillator. Every
//! 100 milliseconds by the kernel's clock it feeds the watchdog if the
//! counter says about the same. The fourth time it sleeps twice as long as
//! it says, as if the kernel's clock ran at half its rate: it stops, and
//! its system has said that this means the safe state (ADR 0039). The task
//! is the program `clocks-feeder` in `tasks/`.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call"
)]

dertos_board_qemu::scenario!("clocks");
