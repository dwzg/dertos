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
//! change: they lie in flash that is to be protected against writing by any
//! other program. Nothing protects them in an emulator, where they are
//! plain memory. The words are kept as records in two pages, so that a
//! loss of power while they are written leaves the old ones or the new
//! (`dertos_boot::pages`, ADR 0037).

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call; reading flash; entering the kernel"
)]

use core::slice;

// Linked for the reset code and the panic handler.
use dertos_board_qemu as _;
use dertos_boot::pages::{self, Pages, Record};
use dertos_boot::{Found, Kept, Refusal, Said, Words, check, start};
use dertos_qemu_update::{SLOTS, erase_page, installed, record, said, tell, write_record};
use dertos_semihosting::{Console, exit};

#[cfg(target_arch = "arm")]
use dertos_arch_cortex_m::first::enter;
#[cfg(target_arch = "riscv32")]
use dertos_arch_riscv32::first::enter;

// `KEY`, `SIGNATURE` and `PLACES`.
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

/// The words of a board: those that only this program has, in two pages
/// after it, and those that the systems have too.
struct Memory;

impl Pages for Memory {
    fn slots(&self) -> usize {
        SLOTS
    }

    fn read(&self, page: usize, slot: usize) -> Record {
        record(page, slot)
    }

    fn write(&mut self, page: usize, slot: usize, record: Record) {
        write_record(page, slot, record);
    }

    fn erase(&mut self, page: usize) {
        erase_page(page);
    }
}

impl Words for Memory {
    fn kept(&mut self) -> Kept {
        pages::kept(self)
    }

    fn said(&self) -> Said {
        let (wanted, good) = said();
        Said { wanted, good }
    }

    fn tell(&mut self, trial: u32) {
        tell(trial);
    }

    fn keep(&mut self, kept: Kept) {
        pages::keep(self, kept);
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

/// How long the watchdog waits, in thousandths of a second, where the
/// chip has started it at reset (ADR 0041): for this program, for the start
/// of the kernel and until the task that feeds the watchdog first runs.
/// That task sets its own times. The chip alone gives half a second.
#[cfg(nucleo)]
const FIRST_FEED: u16 = 4000;

// IMPLEMENTS: REQ-BOOT-005
// IMPLEMENTS: REQ-WDG-003
#[unsafe(no_mangle)]
extern "C" fn dertos_init() {
    #[cfg(nucleo)]
    {
        if dertos_board_qemu::watched() {
            dertos_qemu_watchdog::start(FIRST_FEED, 0);
        }
        dertos_board_qemu::backup();
        dertos_board_qemu::quick();
    }
    installed();
    let [first, second] = PLACES.map(found);
    let started = start(&mut Memory, first, second);
    #[cfg(nucleo)]
    dertos_qemu_update::report_again();
    match started {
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
    fault()
}

/// The flash of the device reports a place that it cannot read, as one is
/// whose writing was cut off by a loss of power: the first stage goes on,
/// unless the place is its own (ADR 0037).
// IMPLEMENTS: REQ-BOOT-008
#[cfg(nucleo)]
#[unsafe(no_mangle)]
extern "C" fn dertos_nmi() {
    if !dertos_qemu_update::passed_over() {
        fault();
    }
}

fn fault() -> ! {
    Console.text("first stage fault\n");
    exit(false)
}
