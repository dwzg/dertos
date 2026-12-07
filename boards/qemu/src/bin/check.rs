//! Scenario: the kernel checks itself again while the system runs.
//!
//! Every four milliseconds the kernel computes the checksum of every image
//! again and compares the two copies of the registers of every task, also
//! of a task that will never run again. The timer brings the kernel in for
//! that when nothing else does: the output shows an entry every four
//! milliseconds between those for the task that sleeps. That a changed
//! image or register is found there is shown by changing one
//! (`cargo xtask inject`). The tasks are the programs `check-*` in
//! `tasks/`.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call"
)]

dertos_board_qemu::scenario!("check");
