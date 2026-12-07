//! The UART of each QEMU machine, for the task that its system gives the
//! device `uart` to.
//!
//! The two Arm machines have another UART than the RISC-V machine. Either
//! sends a byte and raises its interrupt when the byte is out; the task
//! takes the interrupt back before it lets the kernel pass the line on
//! again.
//!
//! A task contains no unsafe code (ADR 0014), and a register is not
//! reached without. So this library does it for the task, behind functions
//! that are safe to call: on the machine that it is built for, the
//! addresses that it writes to are registers of the UART and no memory of
//! any program. The kernel stops a task that calls them without having
//! been given the UART.

#![no_std]
#![allow(
    unsafe_code,
    reason = "A register of a device is read and written through a pointer"
)]
#![cfg(any(target_arch = "arm", target_arch = "riscv32"))]

// `BASE` and `LINE`.
include!(concat!(env!("OUT_DIR"), "/uart.rs"));

/// The CMSDK UART of the Arm machines: registers of a word each.
#[cfg(target_arch = "arm")]
mod registers {
    use super::BASE;

    const DATA: usize = 0;
    const CONTROL: usize = 2;
    const INTERRUPT_CLEAR: usize = 3;

    const TRANSMIT: u32 = 1;
    const TRANSMIT_INTERRUPT: u32 = 1 << 2;

    pub fn send(byte: u8) {
        let uart = BASE as *mut u32;
        // SAFETY: these are registers of the UART; see the crate.
        unsafe {
            uart.add(CONTROL)
                .write_volatile(TRANSMIT | TRANSMIT_INTERRUPT);
            uart.add(DATA).write_volatile(u32::from(byte));
        }
    }

    pub fn acknowledge() {
        let uart = BASE as *mut u32;
        // SAFETY: as in `send`.
        unsafe { uart.add(INTERRUPT_CLEAR).write_volatile(TRANSMIT) };
    }
}

/// The 16550 UART of the RISC-V machine: registers of a byte each. It
/// raises its interrupt for as long as it has nothing to send, so the
/// interrupt is on only from a byte until it is acknowledged.
#[cfg(target_arch = "riscv32")]
mod registers {
    use super::BASE;

    const DATA: usize = 0;
    const INTERRUPT_ENABLE: usize = 1;

    const TRANSMIT_INTERRUPT: u8 = 1 << 1;

    pub fn send(byte: u8) {
        let uart = BASE as *mut u8;
        // SAFETY: these are registers of the UART; see the crate.
        unsafe {
            uart.add(DATA).write_volatile(byte);
            uart.add(INTERRUPT_ENABLE)
                .write_volatile(TRANSMIT_INTERRUPT);
        }
    }

    pub fn acknowledge() {
        let uart = BASE as *mut u8;
        // SAFETY: as in `send`.
        unsafe { uart.add(INTERRUPT_ENABLE).write_volatile(0) };
    }
}

/// Sends `byte`. The UART raises its interrupt when the byte is out, and
/// keeps it raised until [`acknowledge`].
pub fn send(byte: u8) {
    registers::send(byte);
}

/// Takes the interrupt of the UART back.
pub fn acknowledge() {
    registers::acknowledge();
}
