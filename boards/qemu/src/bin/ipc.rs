//! Scenario: messages between tasks.
//!
//! Two tasks send messages to a server and check its answers; the server
//! stops over the last one, and neither keeps waiting for it. A task that
//! may send to nobody sends all the same, another answers a task that
//! does not wait for it, and both are stopped. A task that finds anything
//! other than it must shows up in the output a second later. The tasks
//! are the programs `ipc-*` in `tasks/`.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call"
)]

dertos_board_qemu::scenario!("ipc");
