//! The first I2C bus of the STM32U575, for the task that its system gives
//! the device `i2c` to (ADR 0035).
//!
//! The board has given the bus its clock, its pins and its rate, and
//! turned it on, before a task runs. A task writes bytes to a device on
//! the bus, or reads bytes from one, by its address. Each waits for the
//! bus, byte by byte, and gives up after many times what a byte takes:
//! at 100 kHz a byte is 90 microseconds, too short to wait for through the
//! kernel. A device that does not answer its address is told apart from a
//! bus that does not go on; after the latter the bus is turned off and on
//! again, which ends whatever it was doing.
//!
//! A task contains no unsafe code (ADR 0014), and a register is not
//! reached without. So this library does it for the task, behind functions
//! that are safe to call: on the chip that it is built for, the addresses
//! that it reads and writes are registers of the bus and no memory of any
//! program. The kernel stops a task that calls them without having been
//! given the bus.
//!
//! The registers and their bits are those of the chip's reference manual
//! (RM0456) and of the vendor's device header.

#![no_std]
#![allow(
    unsafe_code,
    reason = "A register of a device is read and written through a pointer"
)]
#![cfg(target_arch = "arm")]

// `BASE`.
include!(concat!(env!("OUT_DIR"), "/i2c.rs"));

/// The registers, by their place in words.
const CONTROL: usize = 0;
const TRANSFER: usize = 1;
const STATUS: usize = 6;
const CLEAR: usize = 7;
const RECEIVED: usize = 9;
const SENT: usize = 10;

/// The bus is on.
const ON: u32 = 1;

/// In `TRANSFER`: read rather than write; begin; the number of bytes, in
/// the third byte; and end the transfer when they are done.
const READ: u32 = 1 << 10;
const BEGIN: u32 = 1 << 13;
const COUNT: u32 = 16;
const END: u32 = 1 << 25;

/// In `STATUS` and `CLEAR`: a byte may be written; a byte has come; the
/// device did not answer; the transfer has ended; the bus went wrong, or
/// another drove it.
const WRITABLE: u32 = 1 << 1;
const READABLE: u32 = 1 << 2;
const UNANSWERED: u32 = 1 << 4;
const ENDED: u32 = 1 << 5;
const WRONG: u32 = 1 << 8 | 1 << 9;

/// How often the status is read before the bus is given up: some thousand
/// times what a byte takes.
const PATIENCE: u32 = 100_000;

/// What went wrong with a transfer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// No device answered the address, or the device did not take a byte.
    Unanswered,
    /// The bus did not go on in time, or went wrong.
    Stuck,
}

fn write_register(register: usize, value: u32) {
    // SAFETY: a register of the bus; see the crate.
    unsafe { core::ptr::write_volatile((BASE as *mut u32).wrapping_add(register), value) };
}

fn read_register(register: usize) -> u32 {
    // SAFETY: as in `write_register`.
    unsafe { core::ptr::read_volatile((BASE as *const u32).wrapping_add(register)) }
}

/// Begins a transfer of `count` bytes with the device at `address`.
fn begin(address: u8, count: usize, read: bool) -> Result<(), Error> {
    let count = u32::try_from(count).ok().filter(|count| *count <= 0xFF);
    let count = count.ok_or(Error::Stuck)?;
    write_register(CLEAR, UNANSWERED | ENDED | WRONG);
    let direction = if read { READ } else { 0 };
    let transfer = u32::from(address) << 1 | direction | count << COUNT | END | BEGIN;
    write_register(TRANSFER, transfer);
    Ok(())
}

/// Waits until `flag` is set, and says what went wrong if it is not.
fn ready(flag: u32) -> Result<(), Error> {
    for _ in 0..PATIENCE {
        let status = read_register(STATUS);
        if status & (UNANSWERED | WRONG) != 0 {
            let error = if status & WRONG != 0 {
                Error::Stuck
            } else {
                Error::Unanswered
            };
            return Err(error);
        }
        if status & flag != 0 {
            return Ok(());
        }
    }
    Err(Error::Stuck)
}

/// Ends a transfer: waits for the bus to say so. After an error the bus is
/// turned off and on again, which ends anything that it was still doing.
fn end(result: Result<(), Error>) -> Result<(), Error> {
    let result = result.and_then(|()| ready(ENDED));
    if result.is_err() {
        write_register(CONTROL, 0);
        write_register(CONTROL, ON);
    }
    write_register(CLEAR, UNANSWERED | ENDED | WRONG);
    result
}

/// Writes `bytes` to the device at `address`, at most 255 of them.
// IMPLEMENTS: REQ-SNS-001
pub fn write(address: u8, bytes: &[u8]) -> Result<(), Error> {
    let sent = begin(address, bytes.len(), false).and_then(|()| {
        bytes.iter().try_for_each(|byte| {
            ready(WRITABLE)?;
            write_register(SENT, u32::from(*byte));
            Ok(())
        })
    });
    end(sent)
}

/// Reads as many bytes as `into` has from the device at `address`, at most
/// 255.
// IMPLEMENTS: REQ-SNS-001
pub fn read(address: u8, into: &mut [u8]) -> Result<(), Error> {
    let received = begin(address, into.len(), true).and_then(|()| {
        into.iter_mut().try_for_each(|byte| {
            ready(READABLE)?;
            // The byte is the lowest of the register.
            *byte = read_register(RECEIVED).to_le_bytes()[0];
            Ok(())
        })
    });
    end(received)
}
