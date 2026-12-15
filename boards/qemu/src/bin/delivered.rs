//! Puts three settings of the chip back to what it is delivered with: the
//! protection of the first stage against writing (ADR 0040), the start of
//! the watchdog by software and not by the reset (ADR 0041), and the error
//! correction of the RAM that the system uses, off (ADR 0045).
//!
//! A chip that starts its watchdog at reset resets itself every half
//! second unless something feeds it, also while a debugger works on it.
//! So this is a program and not a sequence of accesses by the debug probe:
//! it gives itself time first and does the rest in one go. The probe loads
//! it into the RAM of the device. It ends well if there is nothing to put
//! back. Otherwise it puts all back, which resets the chip, and whoever
//! has started it starts it again to hear that it is done.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call; the flash controller"
)]

use core::ptr::{read_volatile, write_volatile};

// Linked for the reset code and the panic handler.
use dertos_board_qemu as _;
use dertos_qemu_watchdog as watchdog;
use dertos_semihosting::{Console, exit};

/// The time for all of it, in thousandths of a second.
const TIME: u16 = 4000;

/// The flash controller (RM0456, 7.9): its two keys, its status, its
/// control, and the two option registers.
const KEY: usize = 0x4002_2008;
const OPTION_KEY: usize = 0x4002_2010;
const STATUS: usize = 0x4002_2020;
const CONTROL: usize = 0x4002_2028;
const OPTIONS: usize = 0x4002_2040;
const GUARDED: usize = 0x4002_2058;

/// Status: an operation is under way; the errors, cleared by writing them.
const BUSY: u32 = 1 << 16;
const ERRORS: u32 = 0x20FA;

/// Control: write the option bytes; load them, which resets the chip;
/// locked.
const WRITE: u32 = 1 << 17;
const LOAD: u32 = 1 << 27;
const LOCKED: u32 = 1 << 31;

/// The watchdog is started by software; the third RAM block is not
/// checked.
const BY_SOFTWARE: u32 = 1 << 16;
const UNCHECKED: u32 = 1 << 23;
const DELIVERED: u32 = BY_SOFTWARE | UNCHECKED;

/// No page is protected. The topmost bit stays one: written as zero it
/// would make the protection one that cannot be taken back.
const NO_PAGE: u32 = 0xFF80_FFFF;

fn read(address: usize) -> u32 {
    // SAFETY: a register of the flash controller, and no memory.
    unsafe { read_volatile(address as *const u32) }
}

fn write(address: usize, value: u32) {
    // SAFETY: as in `read`; this program is in RAM, and nothing else runs.
    unsafe { write_volatile(address as *mut u32, value) };
}

#[unsafe(no_mangle)]
extern "C" fn dertos_init() {
    watchdog::start(TIME, 0);
    let options = read(OPTIONS);
    if options & DELIVERED == DELIVERED && read(GUARDED) == NO_PAGE {
        exit(true);
    }
    while read(STATUS) & BUSY != 0 {}
    write(STATUS, ERRORS);
    if read(CONTROL) & LOCKED != 0 {
        write(KEY, 0x4567_0123);
        write(KEY, 0xCDEF_89AB);
    }
    write(OPTION_KEY, 0x0819_2A3B);
    write(OPTION_KEY, 0x4C5D_6E7F);
    // Every other option stays as it is read.
    write(OPTIONS, options | DELIVERED);
    write(GUARDED, NO_PAGE);
    write(CONTROL, WRITE);
    while read(STATUS) & BUSY != 0 {}
    if read(STATUS) & ERRORS != 0 {
        Console.text("the option bytes are not written\n");
        exit(false);
    }
    write(CONTROL, LOAD);
    loop {
        core::hint::spin_loop();
    }
}

/// Nothing is let through to come here but a fault.
#[unsafe(no_mangle)]
extern "C" fn dertos_trap(_code: u32, _context: *mut u32) -> u32 {
    Console.text("fault\n");
    exit(false)
}
