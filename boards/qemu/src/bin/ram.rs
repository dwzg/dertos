//! Scenario, on the device only and only on request, while the chip checks
//! its memory: wrong bits are planted in memory, one is corrected, and two
//! in a word halt the system.
//!
//! `tester` has the registers of the error correction. It plants one wrong
//! bit in a word of its memory and finds it corrected when it reads it, then
//! two in another word, whose reading the chip reports with an NMI: the
//! hardware has failed, and the kernel halts (ADR 0038, ADR 0045). The task
//! is the program `ram-tester` in `tasks/`.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call"
)]

dertos_board_qemu::scenario!("ram");
