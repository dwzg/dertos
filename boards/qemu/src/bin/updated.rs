//! The system that the scenario `update` installs: the new release,
//! version 2, built for the second of the two places for a system. It runs
//! only as part of that scenario (`update.rs`). Its task is the program
//! `updated-judge` in `tasks/`.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call"
)]

dertos_board_qemu::scenario!("updated");
