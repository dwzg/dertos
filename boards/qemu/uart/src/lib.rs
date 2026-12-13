//! The UART of each machine, for the task that its system gives the
//! device `uart` to.
//!
//! The two emulated Arm machines have another UART than the RISC-V
//! machine, and the chip on the desk has a third. Each sends a byte and
//! raises its interrupt when the byte is out; the task takes the interrupt
//! back before it lets the kernel pass the line on again.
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

/// The UART of the STM32U575: registers of a word each. The board has
/// given it its pin and its rate before a task runs.
///
/// An emulated UART has sent a byte when the byte is written, so its
/// interrupt comes while the task that wrote runs. A real byte takes 43
/// microseconds, in which the kernel would let other tasks run. `send`
/// waits that long, so that the scenarios do on the chip what they do in
/// the emulators; an interrupt that finds its task waiting is something
/// that they do not show on either.
#[cfg(nucleo)]
mod registers {
    use super::BASE;

    const CONTROL: usize = 0;
    const STATUS: usize = 7;
    const DATA: usize = 10;

    const ON: u32 = 1;
    const TRANSMIT: u32 = 1 << 3;
    const SENT_INTERRUPT: u32 = 1 << 6;
    const SENT: u32 = 1 << 6;

    /// Many times what a byte takes, so that `send` ends on a UART that
    /// sends nothing.
    const PATIENCE: u32 = 100_000;

    pub fn send(byte: u8) {
        let uart = BASE as *mut u32;
        // SAFETY: these are registers of the UART; see the crate.
        unsafe {
            // A byte to send takes back that the one before is out.
            core::ptr::write_volatile(uart.add(DATA), u32::from(byte));
            for _ in 0..PATIENCE {
                if core::ptr::read_volatile(uart.add(STATUS)) & SENT != 0 {
                    break;
                }
            }
            core::ptr::write_volatile(uart.add(CONTROL), ON | TRANSMIT | SENT_INTERRUPT);
        }
    }

    pub fn acknowledge() {
        let uart = BASE as *mut u32;
        // SAFETY: as in `send`.
        unsafe { core::ptr::write_volatile(uart.add(CONTROL), ON | TRANSMIT) };
    }
}

/// The CMSDK UART of the emulated Arm machines: registers of a word each.
#[cfg(all(target_arch = "arm", not(nucleo)))]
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
            core::ptr::write_volatile(uart.add(CONTROL), TRANSMIT | TRANSMIT_INTERRUPT);
            core::ptr::write_volatile(uart.add(DATA), u32::from(byte));
        }
    }

    pub fn acknowledge() {
        let uart = BASE as *mut u32;
        // SAFETY: as in `send`.
        unsafe { core::ptr::write_volatile(uart.add(INTERRUPT_CLEAR), TRANSMIT) };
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
            core::ptr::write_volatile(uart.add(DATA), byte);
            core::ptr::write_volatile(uart.add(INTERRUPT_ENABLE), TRANSMIT_INTERRUPT);
        }
    }

    pub fn acknowledge() {
        let uart = BASE as *mut u8;
        // SAFETY: as in `send`.
        unsafe { core::ptr::write_volatile(uart.add(INTERRUPT_ENABLE), 0) };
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
