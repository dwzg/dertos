//! Cuts off the writing of a record in the pages of the first stage, as a
//! loss of power would: a timer resets the device while its flash writes
//! (ADR 0037). What is left is a place that the flash cannot read, which
//! the debug probe cannot make: it writes every place whole.
//!
//! The debug probe loads this program into the RAM of the device, so that
//! it runs on while the flash is busy, and starts it again and again
//! (`cargo xtask board cut`). Every time it looks at the first record. If
//! the flash reports that it cannot read it, the program ends well, and
//! the first stage finds that record when it starts next. Otherwise the
//! program erases the pages and writes the record, and the reset comes a
//! little later than the time before: too early and nothing is written,
//! too late and the record is whole. What is left in between may also
//! look to the flash like one wrong bit, which it corrects to something
//! that was never written. That depends on what is written, so a word of
//! the record is another every time.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call; the timer"
)]

use core::ptr::write_volatile;
use core::sync::atomic::{AtomicBool, Ordering};

use dertos_board_qemu::backup;
use dertos_qemu_update::{erase_page, passed_over, record, report_again, starts, write_record};
use dertos_semihosting::exit;

/// When the timer resets the device, in cycles of the processor from just
/// before the write is asked for: the first time, and how much later each
/// time after that.
const FIRST: u32 = 110;
const STEP: u32 = 2;

/// The last word of what is written, which is not the checksum that would
/// make it a record of the first stage.
const NO_CHECKSUM: u32 = 0xA5C3_0F96;

/// The timer of the processor, and what starts it: it counts the cycles
/// of the processor, and interrupts.
const SYSTICK: *mut u32 = 0xE000_E010 as *mut u32;
const COUNTS_AND_INTERRUPTS: u32 = 0b111;

/// Where the processor is asked to reset the system, and how.
const RESET: *mut u32 = 0xE000_ED0C as *mut u32;
const RESET_REQUEST: u32 = 0x05FA_0004;

/// How many reads in a row must be reported. Bits that are written by half
/// read one way and the other, so a place may be reported at one time and
/// be corrected at the next.
const READS: u32 = 1000;

/// Whether the flash has reported a place that the first stage passes over.
static REPORTED: AtomicBool = AtomicBool::new(false);

// TESTS: REQ-BOOT-008
#[unsafe(no_mangle)]
extern "C" fn dertos_init() {
    backup();
    if (0..READS).all(|_| unreadable()) {
        exit(true);
    }
    erase_page(0);
    erase_page(1);
    let starts = starts();
    let cycles = FIRST.wrapping_add(starts.wrapping_mul(STEP));
    // SAFETY: the timer is this program's. Its interrupt is let through
    // here, where the reset code has held it back.
    unsafe {
        write_volatile(SYSTICK.add(1), cycles);
        write_volatile(SYSTICK.add(2), 0);
        core::arch::asm!("cpsie i");
        write_volatile(SYSTICK, COUNTS_AND_INTERRUPTS);
    }
    write_record(0, 0, [2, 0, starts, NO_CHECKSUM]);
    // The record is whole, and the timer is still to come.
    loop {
        core::hint::spin_loop();
    }
}

/// Whether the flash reports now that it cannot read the first record. The
/// flash gives the sixteen bytes that it has read last again without a
/// look at them, so it is made to read others before.
fn unreadable() -> bool {
    record(1, 0);
    REPORTED.store(false, Ordering::Relaxed);
    report_again();
    record(0, 0);
    REPORTED.load(Ordering::Relaxed)
}

/// The timer: the write that is under way is cut off.
#[unsafe(no_mangle)]
extern "C" fn dertos_trap(_code: u32, _context: *mut u32) -> u32 {
    // SAFETY: the processor's own request for a reset of the system.
    unsafe { write_volatile(RESET, RESET_REQUEST) };
    loop {
        core::hint::spin_loop();
    }
}

/// The flash reports a place that it cannot read.
#[unsafe(no_mangle)]
extern "C" fn dertos_nmi() {
    REPORTED.store(passed_over(), Ordering::Relaxed);
}
