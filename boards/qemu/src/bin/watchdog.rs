//! Scenario, on the device only: a task feeds the watchdog while another
//! shows signs of life, and stops feeding it when they stop.
//!
//! `worker` shows a sign of life every 20 milliseconds, ten times, and
//! then hangs: it runs on and never enters the kernel again. `feeder` has
//! the chip's watchdog, which it starts with 100 milliseconds, and feeds it
//! at each sign that comes in time. When the eleventh does not, it stops.
//! A tenth of a second after the last feeding the watchdog resets the chip
//! (ADR 0034). The tasks are the programs `watchdog-*` in `tasks/`.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call"
)]

dertos_board_qemu::scenario!("watchdog");
