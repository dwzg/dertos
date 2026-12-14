//! Scenario, on the device only: the supply falls, and the system goes to
//! its safe state.
//!
//! `guard` is the most urgent task and has the interrupt of the chip's
//! supply monitor. It raises that interrupt itself after 15 ms, because
//! nothing here can lower the supply, and waits for it. Then it stops, and
//! its system has said that this means the safe state (ADR 0042). `worker`
//! wakes every ten milliseconds and would go on. The tasks are the programs
//! `supply-*` in `tasks/`.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call"
)]

dertos_board_qemu::scenario!("supply");
