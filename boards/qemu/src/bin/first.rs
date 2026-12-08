//! The first stage of the emulated boards: the program that runs at reset.
//!
//! It starts the kernel if the list of the images of the system is signed
//! with the key that this program is built with, and every image is the
//! one listed (`dertos_boot`, ADR 0029). Otherwise it prints why not, and
//! the emulation ends as failed. It prints nothing when it starts a
//! system, so that a scenario prints what it printed before there was a
//! first stage.
//!
//! On a device this program is what must not change: it lies in flash that
//! is protected against writing. Nothing protects it in an emulator.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call; reading flash; entering the kernel"
)]

use core::slice;

// Linked for the reset code and the panic handler.
use dertos_board_qemu as _;
use dertos_boot::{Refusal, check};
use dertos_semihosting::{Console, exit};

#[cfg(target_arch = "arm")]
use dertos_arch_cortex_m::first::enter;
#[cfg(target_arch = "riscv32")]
use dertos_arch_riscv32::first::enter;

// `KEY`, `SIGNATURE`, `LIST` and `END`.
include!(concat!(env!("OUT_DIR"), "/first.rs"));

/// The length of a list.
const LISTED: u32 = dertos_boot::LIST as u32;

/// Where the signature of the list is: after the list.
const SIGNED: u32 = LIST + LISTED;

/// The `length` bytes of flash from `start`, if they lie where a system
/// does: after this program.
fn flash(start: u32, length: u32) -> Option<&'static [u8]> {
    let end = start.checked_add(length)?;
    if start < LIST || end > END {
        return None;
    }
    // SAFETY: the bytes lie in the flash of the machine, after this
    // program, so none of them is at address zero. Nothing writes flash
    // while this program runs, and it does not return.
    Some(unsafe { slice::from_raw_parts(start as usize as *const u8, length as usize) })
}

/// Where the kernel starts, if the system in flash is a signed one.
fn checked() -> Result<u32, Refusal> {
    let list = flash(LIST, LISTED).ok_or(Refusal::List)?;
    let signature = flash(SIGNED, SIGNATURE).ok_or(Refusal::List)?;
    check(&KEY, list, signature, flash)
}

// IMPLEMENTS: REQ-BOOT-001
// IMPLEMENTS: REQ-BOOT-002
#[unsafe(no_mangle)]
extern "C" fn dertos_init() {
    let reason = match checked() {
        // SAFETY: the kernel of a signed system is linked where the list
        // says its image is, and it starts there or has its vector table
        // there, as the architecture has it.
        Ok(kernel) => unsafe { enter(kernel) },
        Err(Refusal::Signature) => "bad signature\n",
        Err(Refusal::List) => "bad list\n",
        Err(Refusal::Image) => "bad image\n",
    };
    Console.text(reason);
    exit(false)
}

/// The first stage takes no trap: any is a failure, and nothing is started.
#[unsafe(no_mangle)]
extern "C" fn dertos_trap(_code: u32, _context: *mut u32) -> u32 {
    Console.text("first stage fault\n");
    exit(false)
}
