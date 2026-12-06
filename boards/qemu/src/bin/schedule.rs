//! Scenario: scheduling by priority and time.
//!
//! Two periodic tasks of different priority run a few rounds and then stop,
//! while a background task computes and is preempted by them. The tasks
//! are the programs `schedule-*` in `tasks/`.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call"
)]

dertos_board_qemu::scenario!("schedule");
