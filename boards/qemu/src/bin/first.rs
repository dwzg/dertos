//! The first stage of the emulated boards: the program that runs at reset.
//!
//! A board has two places for a system (ADR 0030). In each the first
//! stage looks for a list of images that is signed with the key that this
//! program is built with, and whose every image is the one listed
//! (`dertos_boot`, ADR 0029). Which of the systems that it finds starts
//! is decided by the proven core, from their versions, from the two words
//! that this program keeps, and from the words that the system that ran
//! has left. If none starts it prints why not, for the first place and
//! then for the second, and the emulation ends as failed. It prints nothing when it starts a system, so
//! that a scenario prints what it printed before there was a first stage.
//!
//! On a device this program and the words that it keeps are what must not
//! change: they lie in flash that is protected against writing. Nothing
//! protects them in an emulator, where they are plain memory.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call; reading flash; entering the kernel"
)]

use core::slice;

// Linked for the reset code and the panic handler.
use dertos_board_qemu as _;
use dertos_boot::{Found, Kept, Refusal, Said, Words, check, start};
use dertos_qemu_update::{said, tell};
use dertos_semihosting::{Console, exit};

#[cfg(target_arch = "arm")]
use dertos_arch_cortex_m::first::enter;
#[cfg(target_arch = "riscv32")]
use dertos_arch_riscv32::first::enter;

// `KEY`, `SIGNATURE`, `PLACES` and `KEPT`.
include!(concat!(env!("OUT_DIR"), "/first.rs"));

/// The length of a list.
const LISTED: u32 = dertos_boot::LIST as u32;

/// The system in the place whose list is at `list` and which ends at
/// `end`, if it holds one that is signed and whole. No image is taken
/// from outside the place.
// IMPLEMENTS: REQ-BOOT-001
// IMPLEMENTS: REQ-BOOT-002
fn found((list, end): (u32, u32)) -> Result<Found, Refusal> {
    let flash = |start: u32, length: u32| {
        if start < list || start.checked_add(length)? > end {
            return None;
        }
        // SAFETY: the bytes lie in the flash of the machine, after this
        // program, so none of them is at address zero. Nothing writes
        // them while this program reads them.
        Some(unsafe { slice::from_raw_parts(start as usize as *const u8, length as usize) })
    };
    let listed = flash(list, LISTED).ok_or(Refusal::List)?;
    let signature = flash(list.saturating_add(LISTED), SIGNATURE).ok_or(Refusal::List)?;
    check(&KEY, listed, signature, flash)
}

/// The words of an emulated board: two that only this program has, and
/// those that the systems have too.
struct Memory;

impl Words for Memory {
    fn kept(&self) -> Kept {
        let kept = KEPT as *const u32;
        // SAFETY: the two words after this program are its own.
        let (least, trial) = unsafe {
            (
                core::ptr::read_volatile(kept),
                core::ptr::read_volatile(kept.add(1)),
            )
        };
        Kept { least, trial }
    }

    fn said(&self) -> Said {
        let (wanted, good) = said();
        Said { wanted, good }
    }

    fn tell(&mut self, trial: u32) {
        tell(trial);
    }

    /// Two words are written one after the other: an emulated board
    /// loses no power in between.
    fn keep(&mut self, Kept { least, trial }: Kept) {
        let kept = KEPT as *mut u32;
        // SAFETY: as in `kept`.
        unsafe {
            core::ptr::write_volatile(kept, least);
            core::ptr::write_volatile(kept.add(1), trial);
        }
    }
}

/// Why a place holds no system that starts.
fn why(refusal: Refusal) -> &'static str {
    match refusal {
        Refusal::Signature => "bad signature",
        Refusal::List => "bad list",
        Refusal::Image => "bad image",
        Refusal::Old => "old system",
    }
}

// IMPLEMENTS: REQ-BOOT-005
#[unsafe(no_mangle)]
extern "C" fn dertos_init() {
    let [first, second] = PLACES.map(found);
    match start(&mut Memory, first, second) {
        // SAFETY: the kernel of a signed system is linked where the list
        // says its image is, and it starts there or has its vector table
        // there, as the architecture has it.
        Ok(kernel) => unsafe { enter(kernel) },
        Err([first, second]) => {
            Console
                .text("no system: ")
                .text(why(first))
                .text(", ")
                .text(why(second))
                .text("\n");
            exit(false)
        }
    }
}

/// The first stage takes no trap: any is a failure, and nothing is started.
#[unsafe(no_mangle)]
extern "C" fn dertos_trap(_code: u32, _context: *mut u32) -> u32 {
    Console.text("first stage fault\n");
    exit(false)
}
