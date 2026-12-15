//! The error correction of the STM32U575's RAM, for a task that its system
//! gives the device `ram` to, to try it (ADR 0045).
//!
//! Once an option bit says so, the chip keeps seven check bits with every
//! word of the part of its third RAM block that the board uses: it corrects
//! one wrong bit of a word when it reads it, and reports two, which the
//! first stage has it do with an NMI. While the correction is paused, the
//! chip writes words and leaves their check bits as they were. So a task
//! that has the registers of the correction can plant wrong bits in a word
//! of its own memory: it writes the word whole, then again with some bits
//! changed while the correction is paused, and turns it on again (RM0456,
//! 6.3.2).
//!
//! Nothing else may write memory while the correction is paused, or what
//! it writes would be wrong as well. The instructions from the pause to the
//! end of it are one piece of assembly that touches no memory but the word,
//! and the task calls it when no interrupt is due.
//!
//! A task contains no unsafe code (ADR 0014), and a register is not reached
//! without. So this library does it for the task, behind functions that are
//! safe to call: the addresses that it uses are registers of the correction
//! and a word that the caller has. The kernel stops a task that calls it
//! without having been given the device.

#![no_std]
#![allow(
    unsafe_code,
    reason = "A register of a device and a planted word are written through pointers"
)]
#![cfg(target_arch = "arm")]

use core::ptr::{read_volatile, write_volatile};

// `BASE`.
include!(concat!(env!("OUT_DIR"), "/ram.rs"));

/// The registers, by their place in bytes: the control, and where the keys
/// go that let the correction be paused.
const CONTROL: usize = 0x00;
const KEY: usize = 0x24;

/// Control: the correction is on.
const ON: u32 = 1;

/// The keys, in this order.
const FIRST_KEY: u32 = 0xAE;
const SECOND_KEY: u32 = 0x75;

/// Writes `value` into `word`, and writes it again with the bits `wrong`
/// changed while the correction is paused. When the word is read next, the
/// chip finds as many bits wrong as `wrong` has. If the correction is off,
/// the word is only written with those bits changed: the control is left
/// as it is, for the chip would else check memory whose check bits it has
/// never written.
pub fn plant(word: &mut u32, value: u32, wrong: u32) {
    let word: *mut u32 = word;
    let control = BASE.wrapping_add(CONTROL) as *mut u32;
    // SAFETY: `word` is a word of the caller's; the rest are registers of
    // the correction and no memory (see the crate).
    unsafe {
        write_volatile(word, value);
        let was = read_volatile(control);
        core::arch::asm!(
            "str {first}, [{key}]",
            "str {second}, [{key}]",
            "str {off}, [{control}]",
            "str {wrong}, [{word}]",
            "str {was}, [{control}]",
            // The correction works again once it says so.
            "3:",
            "ldr {off}, [{control}]",
            "eor {off}, {off}, {was}",
            "tst {off}, #1",
            "bne 3b",
            first = in(reg) FIRST_KEY,
            second = in(reg) SECOND_KEY,
            key = in(reg) BASE.wrapping_add(KEY),
            control = in(reg) control,
            off = inout(reg) was & !ON => _,
            was = in(reg) was,
            wrong = in(reg) value ^ wrong,
            word = in(reg) word,
            options(nostack),
        );
    }
}

/// What `word` holds, read from memory.
pub fn read(word: &u32) -> u32 {
    // SAFETY: a word of the caller's.
    unsafe { read_volatile(word) }
}
