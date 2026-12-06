//! Scenario: tasks that reach outside their own memory.
//!
//! Each task but one reads, writes or executes memory that is not its own
//! to read, write or execute, and is stopped; the one that does nothing
//! wrong, and is the most critical, finishes. The tasks are the programs
//! `isolation-*` in `tasks/`.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call"
)]

dertos_board_qemu::scenario!("isolation");
