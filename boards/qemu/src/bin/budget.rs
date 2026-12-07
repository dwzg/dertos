//! Scenario: a task that never gives up the processor is stopped when its
//! budget is used up.
//!
//! `hog` loops for ever and may run for three milliseconds in every ten.
//! After three it is stopped, which is its fault, and its supervisor is
//! told. Restarted at once, it has nothing left and starts only when its
//! period is over; then it is stopped again, and stays so. `worker` is less
//! urgent and runs whenever `hog` is stopped: never more than three
//! milliseconds late. The tasks are the programs `budget-*` in `tasks/`.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call"
)]

dertos_board_qemu::scenario!("budget");
