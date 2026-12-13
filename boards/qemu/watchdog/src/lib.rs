//! The independent watchdog of the STM32U575, for the task that its
//! system gives the device `watchdog` to (ADR 0034).
//!
//! Once started, the watchdog counts down from the time that it is given
//! and resets the chip when it gets to nothing; feeding it starts the count
//! again. It can also be given the earliest time for feeding: fed before
//! that, it resets the chip as well, so that a task that feeds without
//! end, or a system that runs too fast, does not keep it quiet. Nothing
//! but a reset stops it. It counts the chip's slow internal oscillator of
//! 32 kHz, divided by 32: a thousand times a second, exact to the few
//! percent that the oscillator is. The kernel's clock counts the same
//! oscillator on this board, so the two agree with each other.
//!
//! A task contains no unsafe code (ADR 0014), and a register is not
//! reached without. So this library does it for the task, behind functions
//! that are safe to call: on the chip that it is built for, the addresses
//! that it reads and writes are registers of the watchdog and no memory of
//! any program. The kernel stops a task that calls them without having
//! been given the watchdog.
//!
//! The registers and their bits are those of the chip's reference manual
//! (RM0456) and of the vendor's device header; the order of the steps in
//! [`start`] is the vendor's.

#![no_std]
#![allow(
    unsafe_code,
    reason = "A register of a device is read and written through a pointer"
)]
#![cfg(target_arch = "arm")]

// `BASE`.
include!(concat!(env!("OUT_DIR"), "/watchdog.rs"));

/// The registers, by their place in words.
const KEY: usize = 0;
const PRESCALER: usize = 1;
const RELOAD: usize = 2;
const STATUS: usize = 3;
const WINDOW: usize = 4;

/// What the key register is told: start, let the other registers be
/// written, and feed.
const START: u32 = 0xCCCC;
const ACCESS: u32 = 0x5555;
const FEED: u32 = 0xAAAA;

/// The oscillator divided by 32.
const BY_32: u32 = 3;

/// The longest time that the watchdog counts, in thousandths of a second.
const LONGEST: u32 = 0xFFF;

/// The prescaler, the time and the window are still being taken over.
const UPDATING: u32 = 0b111;

fn write(register: usize, value: u32) {
    // SAFETY: a register of the watchdog; see the crate.
    unsafe { core::ptr::write_volatile((BASE as *mut u32).wrapping_add(register), value) };
}

fn read(register: usize) -> u32 {
    // SAFETY: as in `write`.
    unsafe { core::ptr::read_volatile((BASE as *const u32).wrapping_add(register)) }
}

/// Starts the watchdog, which resets the chip unless it is fed no later
/// than `timeout_ms` thousandths of a second after the last time, and no
/// earlier than `earliest_ms`. A time longer than 4095 counts as 4095. If
/// the watchdog runs already, it is given these times and counts from
/// now.
// IMPLEMENTS: REQ-WDG-001
pub fn start(timeout_ms: u16, earliest_ms: u16) {
    let reload = u32::from(timeout_ms).min(LONGEST);
    let window = reload.saturating_sub(u32::from(earliest_ms));
    write(KEY, START);
    write(KEY, ACCESS);
    write(PRESCALER, BY_32);
    write(RELOAD, reload);
    // If the watchdog does not take these over, it resets the chip after
    // the half second that it starts with.
    while read(STATUS) & UPDATING != 0 {}
    // A new window starts the count again as feeding does; with the window
    // that is set already (none, after a reset), feeding does.
    if read(WINDOW) == window {
        write(KEY, FEED);
    } else {
        write(WINDOW, window);
    }
}

/// Feeds the watchdog: it counts from now again, if it is not too early.
// IMPLEMENTS: REQ-WDG-001
pub fn feed() {
    write(KEY, FEED);
}
