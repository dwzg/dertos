//! Scenario: a task waits for a message, but no longer than until a time.
//!
//! `sensor` gives a sign of life every three milliseconds, three times,
//! and then falls silent. `monitor` waits for each sign until a time by
//! which it must have come: three times it comes, and the fourth time
//! `monitor` runs again at its time, with nothing, and so has noticed the
//! silence. Then it waits for a message of `client` in the same way, which
//! comes in time and is answered. The tasks are the programs `timeout-*`
//! in `tasks/`.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call"
)]

dertos_board_qemu::scenario!("timeout");
