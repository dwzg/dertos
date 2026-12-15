//! Scenario: a key that one task keeps.
//!
//! The device's key lies in a page of flash that its system gives one task,
//! the keeper. Another task asks the keeper for tags and checks them; a
//! third reads the page itself and is stopped (ADR 0047). The tasks are the
//! programs `keys-*` in `tasks/`.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call"
)]

dertos_board_qemu::scenario!("keys");
