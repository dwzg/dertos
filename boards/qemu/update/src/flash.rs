//! The flash of the STM32U575 (RM0456): two banks of 1 MiB, each erased a
//! page of 8 KiB at a time and written sixteen bytes at a time, into a
//! place that is erased. The controller is locked after every operation.
//! While it works, reading the same bank waits.
//!
//! What the controller reports when an operation fails is not looked at:
//! whoever writes reads back what is there, and the pages of the first
//! stage are made so that a record that is not there or not whole costs
//! nothing (`dertos_boot::pages`).
//!
//! The flash keeps a code for every sixteen bytes. It corrects one wrong
//! bit of them and detects two. Sixteen bytes whose writing was cut off
//! can fail it: then every read of them gives something, not always what
//! is there, and raises the processor's non-maskable interrupt; or they
//! look like one wrong bit, and are corrected to what nobody has written
//! (ADR 0037).

/// The registers of the controller: its key, its status and its control.
const FLASH: usize = 0x4002_2000;
const KEY: usize = FLASH + 0x08;
const STATUS: usize = FLASH + 0x20;
const CONTROL: usize = FLASH + 0x28;
const CODE: usize = FLASH + 0x30;

/// The two words that unlock the controller, one after the other.
const KEYS: [u32; 2] = [0x4567_0123, 0xCDEF_89AB];

/// Control: write; erase a page, whose number is in the bits from
/// `PAGE_NUMBER` on, in the second bank with `SECOND_BANK`; start the
/// erasing; locked.
const WRITE: u32 = 1;
const ERASE: u32 = 1 << 1;
const PAGE_NUMBER: u32 = 3;
const SECOND_BANK: u32 = 1 << 11;
const START: u32 = 1 << 16;
const LOCKED: u32 = 1 << 31;

/// Status: an operation is under way; it has ended; the errors it can
/// report, cleared by writing them.
const BUSY: u32 = 1 << 16;
const ENDED: u32 = 1;
const ERRORS: u32 = 0x20FA;

/// Code: two wrong bits were detected, or one corrected; cleared by
/// writing them. While either is set nothing else is reported, and the
/// other bits say where the one reported was: the offset in its bank, the
/// second bank, or the flash of the chip's vendor.
const DETECTED: u32 = 1 << 31;
const CORRECTED: u32 = 1 << 30;
const OF_THE_VENDOR: u32 = 1 << 22;
const IN_SECOND_BANK: u32 = 1 << 21;
const OFFSET: u32 = 0xF_FFFF;

/// Where the flash begins, how large a bank is, and a page.
const BASE: usize = 0x0800_0000;
const BANK: usize = 1 << 20;
const PAGE: usize = 8 << 10;

fn read(register: usize) -> u32 {
    // SAFETY: a register of the controller; see the crate.
    unsafe { core::ptr::read_volatile(register as *const u32) }
}

fn write(register: usize, value: u32) {
    // SAFETY: as in `read`.
    unsafe { core::ptr::write_volatile(register as *mut u32, value) }
}

/// Does `work` with the controller unlocked and its last report cleared,
/// waits until it is done, and locks the controller again.
fn operate(work: impl FnOnce()) {
    while read(STATUS) & BUSY != 0 {}
    if read(CONTROL) & LOCKED != 0 {
        for key in KEYS {
            write(KEY, key);
        }
    }
    write(STATUS, ERRORS | ENDED);
    work();
    while read(STATUS) & BUSY != 0 {}
    write(CONTROL, LOCKED);
}

/// Erases the page in which `address` lies.
// IMPLEMENTS: REQ-BOOT-006
pub fn erase(address: usize) {
    let offset = address.wrapping_sub(BASE);
    let bank = if offset >= BANK { SECOND_BANK } else { 0 };
    #[expect(clippy::cast_possible_truncation, reason = "a bank has 128 pages")]
    let page = ((offset % BANK) / PAGE) as u32;
    let erase = ERASE | bank | page << PAGE_NUMBER;
    operate(|| {
        write(CONTROL, erase);
        write(CONTROL, erase | START);
    });
}

/// Writes the four words of `record` at `address`, a multiple of sixteen
/// whose sixteen bytes are erased.
// IMPLEMENTS: REQ-BOOT-006
pub fn program(address: usize, record: [u32; 4]) {
    operate(|| {
        write(CONTROL, WRITE);
        for (word, value) in record.into_iter().enumerate() {
            // SAFETY: the caller gives the place of a record in flash.
            unsafe { core::ptr::write_volatile((address as *mut u32).add(word), value) };
        }
    });
}

/// Takes back the report of a place that cannot be read, and says where it
/// is; `None` if there is no such report or the place is the vendor's.
// IMPLEMENTS: REQ-BOOT-008
pub fn unreadable() -> Option<usize> {
    let report = read(CODE);
    if report & DETECTED == 0 || report & OF_THE_VENDOR != 0 {
        return None;
    }
    report_again();
    let bank = if report & IN_SECOND_BANK != 0 {
        BANK
    } else {
        0
    };
    let offset = (report & OFFSET) as usize;
    Some(BASE.wrapping_add(bank).wrapping_add(offset))
}

/// Takes back what was reported, so that the next place that cannot be
/// read is reported: as long as the report of a corrected bit stands, none
/// is.
// IMPLEMENTS: REQ-BOOT-008
pub fn report_again() {
    write(CODE, DETECTED | CORRECTED);
    // The controller has taken the write when it answers a read.
    read(CODE);
}
