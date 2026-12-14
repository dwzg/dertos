//! A timer of the STM32U575 (TIM6, RM0456), for the task that its system
//! gives the device `timer` to: it raises its interrupt once, a given time
//! after it was started.
//!
//! What comes from outside a chip comes when the task that waits for it
//! does something else or nothing. This timer stands in for that: its
//! interrupt comes while its task waits (ADR 0032).
//!
//! A task contains no unsafe code (ADR 0014), and a register is not
//! reached without. So this library does it for the task, behind functions
//! that are safe to call: the addresses that it writes to are registers of
//! the timer and no memory of any program. The kernel stops a task that
//! calls them without having been given the timer.

#![no_std]
#![allow(
    unsafe_code,
    reason = "A register of a device is written through a pointer"
)]
#![cfg(target_arch = "arm")]

// `BASE` and `LINE`.
include!(concat!(env!("OUT_DIR"), "/timer.rs"));

/// The registers, by their place in words.
const CONTROL: usize = 0;
const INTERRUPTS: usize = 3;
const STATUS: usize = 4;
const EVENT: usize = 5;
const DIVIDER: usize = 10;
const LAST: usize = 11;

/// Control: the timer counts, once, and raises its interrupt only when it
/// has counted to the end.
const COUNTS: u32 = 1;
const ONLY_AT_THE_END: u32 = 1 << 2;
const ONCE: u32 = 1 << 3;

/// Interrupts: at the end. Event: what is in the registers counts from now.
const AT_THE_END: u32 = 1;
const TAKE_OVER: u32 = 1;

/// The timer has the clock of the processor, 160 MHz: a count of it is a
/// microsecond.
const BY_160: u32 = 159;

fn write(register: usize, value: u32) {
    // SAFETY: a register of the timer; see the crate.
    unsafe { core::ptr::write_volatile((BASE as *mut u32).wrapping_add(register), value) }
}

/// Has the timer raise its interrupt once, in `microseconds` and one more,
/// and keep it raised until [`acknowledge`].
pub fn start(microseconds: u16) {
    write(CONTROL, ONLY_AT_THE_END | ONCE);
    write(DIVIDER, BY_160);
    write(LAST, u32::from(microseconds));
    write(EVENT, TAKE_OVER);
    write(INTERRUPTS, AT_THE_END);
    write(CONTROL, ONLY_AT_THE_END | ONCE | COUNTS);
}

/// Takes the interrupt of the timer back.
pub fn acknowledge() {
    write(STATUS, 0);
}
