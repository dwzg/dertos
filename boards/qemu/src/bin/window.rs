//! Scenario, on the device only: a watchdog that is fed too early resets
//! the chip.
//!
//! The same `feeder` as in the scenario `watchdog` starts the watchdog so
//! that it may not be fed sooner than ten milliseconds after the last
//! time. `worker` shows its third sign of life five milliseconds after its
//! second, and the watchdog, fed then, resets the chip (ADR 0034). The
//! tasks are the programs `window-*` in `tasks/`.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call"
)]

dertos_board_qemu::scenario!("window");
