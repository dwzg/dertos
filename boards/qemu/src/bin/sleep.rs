//! Scenario: how deep the machine sleeps while no task runs.
//!
//! The machine has two sleep states: waking takes one millisecond from the
//! first and five from the second. While the guard waits for a message, the
//! machine does not sleep at all, because the guard allows half a
//! millisecond for waking. Once it has stopped, the listener still waits,
//! and the machine sleeps in the first state, in which the UART of the
//! listener works. Once that has stopped too, only the sampler sleeps, and
//! the machine sleeps as deep as the time until it is due allows: the timer
//! comes early by the time that waking takes, and what is left is spent in
//! a lighter sleep. The tasks are the programs `sleep-*` in `tasks/`.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call"
)]

dertos_board_qemu::scenario!("sleep");
