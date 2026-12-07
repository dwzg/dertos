//! Scenario: a driver task, its device and the interrupt of the device.
//!
//! The driver has the UART of the machine. A client sends it text in
//! messages; the driver sends each byte to the UART and waits for the
//! interrupt that says the byte is out, which reaches it as a
//! notification. The kernel holds the interrupt back from then on, until
//! the driver, having taken it back in the UART, lets it through again.
//! What the UART has sent is part of the output. A task that writes to the
//! UART without having it, and one that lets the interrupt of the UART
//! through although it belongs to the driver, are stopped. A task that
//! finds anything other than it must shows up in the output a second
//! later. The tasks are the programs `irq-*` in `tasks/`.
//!
//! In the emulator the UART has sent a byte as soon as it is written, so
//! the interrupt always finds the driver running. That an interrupt wakes
//! a task that waits, while another task or none runs, is tested on the
//! development machine.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call"
)]

dertos_board_qemu::scenario!("irq");
