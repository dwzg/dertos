//! A counter of the oscillator that the watchdog of the STM32U575 counts,
//! for the task that its system gives the device `counter` to (ADR 0039).
//!
//! The kernel's clock counts the board's crystal, the watchdog the chip's
//! slow internal oscillator. If one of them runs at a wrong rate, the
//! other is right, and a task that reads this counter at two times of the
//! kernel can tell: it counts about a thousandth of a second each, exact
//! to the few percent that the oscillator is. It counts in every sleep
//! state of the board.
//!
//! The counter is the chip's first low-power timer (LPTIM1, RM0456). The
//! board gives it its oscillator and its clock on the bus.
//!
//! A task contains no unsafe code (ADR 0014), and a register is not
//! reached without. So this library does it for the task, behind functions
//! that are safe to call: the addresses that it reads and writes are
//! registers of the timer and no memory of any program. The kernel stops a
//! task that calls them without having been given the counter.

#![no_std]
#![allow(
    unsafe_code,
    reason = "A register of a device is read and written through a pointer"
)]
#![cfg(target_arch = "arm")]

// `BASE`.
include!(concat!(env!("OUT_DIR"), "/counter.rs"));

/// The registers, by their place in words.
const SETTINGS: usize = 3;
const CONTROL: usize = 4;
const LAST: usize = 6;
const COUNT: usize = 7;

/// The oscillator divided by 32.
const BY_32: u32 = 0b101 << 9;

/// The timer is on, and it counts over and over.
const ON: u32 = 1;
const COUNTS: u32 = 1 << 2;

fn write(register: usize, value: u32) {
    // SAFETY: a register of the timer; see the crate.
    unsafe { core::ptr::write_volatile((BASE as *mut u32).wrapping_add(register), value) };
}

fn read(register: usize) -> u32 {
    // SAFETY: as in `write`.
    unsafe { core::ptr::read_volatile((BASE as *const u32).wrapping_add(register)) }
}

/// Starts the counter. It is not waited for: if the oscillator stands
/// still, it counts nothing, which is what [`count`] then says.
// IMPLEMENTS: REQ-WDG-002
pub fn start() {
    write(SETTINGS, BY_32);
    write(CONTROL, ON);
    write(LAST, u32::from(u16::MAX));
    write(CONTROL, ON | COUNTS);
}

/// How many thousandths of a second the oscillator has counted since
/// [`start`], which begins at zero again after 65 535.
// IMPLEMENTS: REQ-WDG-002
pub fn count() -> u16 {
    // The timer counts another clock than the bus, so a value may be read
    // while it changes: one that is read twice is right.
    loop {
        let [value, again] = [read(COUNT), read(COUNT)];
        if value == again {
            return u16::try_from(value).unwrap_or(u16::MAX);
        }
    }
}
