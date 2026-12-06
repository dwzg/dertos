//! Scenario: tasks that misbehave.
//!
//! Each of four tasks does something that a task must not do, and is
//! stopped; a fifth, the least urgent, does nothing wrong and finishes.
//! The tasks are the programs `faults-*` in `tasks/`.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call"
)]

dertos_board_qemu::scenario!("faults");
