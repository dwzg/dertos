//! The words through which a system of the QEMU machines and their first
//! stage tell each other of updates (ADR 0030).
//!
//! They are five words in memory that keeps what is written to it when
//! the machine is reset, as flash does. The system writes the version
//! that it wants tried and the version that it has found to run well. The
//! first stage takes both back at every start and writes the version that
//! is on trial. The fourth word is for the systems of the scenario
//! `update`, which count their starts in it. The same scenario installs a
//! system: the emulator or the debug probe has put the images where they
//! belong, and the list of them with its signature in the second page of
//! the second place, as if the system had received both. A system asks
//! for it to be installed ([`install`], the fifth word); at the next start
//! the first stage writes the list to where it looks for it
//! ([`installed`]). No task writes flash: on the device the controller of
//! the flash erases whatever page it is told to, so a task that had it
//! could erase the first stage and the words that it keeps (ADR 0037).
//!
//! The first stage numbers every start in the pages where it keeps its own
//! words, and leaves the number in a word of its own, the device `start`,
//! for a task that tells what it says from what an earlier start said
//! (ADR 0048). Only the device has that word, a backup register: what a
//! task writes there misleads that task alone, and the first stage writes
//! it anew at every start.
//!
//! On the NUCLEO-U575ZI-Q the words are in the backup registers of the
//! chip, which keep what they hold through a reset and lose it with the
//! power: so a system that the power fails under has said nothing (ADR
//! 0037). The first stage keeps its own words in the flash after itself,
//! in two pages of records (`dertos_boot::pages`); this library reads,
//! writes and erases them, on the device with its flash driver.
//!
//! A task contains no unsafe code (ADR 0014), and memory at an address is
//! not reached without. So this library does it for the task, behind
//! functions that are safe to call: on the machine that it is built for,
//! the addresses that it reads and writes are these words and pages, and
//! no memory of any program. The kernel stops a task that calls them
//! without having been given the device `words`. The first stage and the
//! kernel image of a board use the same functions; only the first stage
//! uses those that write flash.

#![no_std]
#![allow(
    unsafe_code,
    reason = "Words at an address are read and written through a pointer"
)]
#![cfg(any(target_arch = "arm", target_arch = "riscv32"))]

// `WORDS`, `START`, `STAGED`, `LIST`, `PAGE`, `KEPT` and `KEPT_PAGE`.
include!(concat!(env!("OUT_DIR"), "/update.rs"));

#[cfg(nucleo)]
mod flash;

/// The words, in their order.
const WANTED: usize = 0;
const GOOD: usize = 1;
const TRIAL: usize = 2;
const STARTS: usize = 3;
const INSTALL: usize = 4;

fn read(word: usize) -> u32 {
    // SAFETY: this is one of the words; see the crate.
    unsafe { core::ptr::read_volatile((WORDS as *const u32).add(word)) }
}

fn write(word: usize, value: u32) {
    // SAFETY: as in `read`.
    unsafe { core::ptr::write_volatile((WORDS as *mut u32).add(word), value) }
}

/// The version that the first stage has started on trial, or zero. The
/// system that runs is on trial if this is its version.
pub fn trial() -> u32 {
    read(TRIAL)
}

/// Asks the first stage to try the system of `version` at the next start.
pub fn want(version: u32) {
    write(WANTED, version);
}

/// Tells the first stage that the system of `version` runs well.
pub fn good(version: u32) {
    write(GOOD, version);
}

/// How often this function was called since the machine was switched on,
/// by whatever system. The first stage leaves the count alone.
pub fn starts() -> u32 {
    let starts = read(STARTS);
    write(STARTS, starts.wrapping_add(1));
    starts
}

/// Asks the first stage to install the system that was received: to
/// write the list of its images and its signature to where it looks for
/// the list of the second place, at the next start.
// IMPLEMENTS: REQ-BOOT-007
pub fn install() {
    write(INSTALL, 1);
}

/// For the first stage: installs the system that was received if the
/// system that ran has asked for it, and takes the request back. The list
/// is written last of all that makes the system, and until it is whole the
/// second place holds none. A start that a reset cuts off leaves the
/// request, and the next one writes the list again; with the power the
/// device loses the request too, and a system has to ask again.
// IMPLEMENTS: REQ-BOOT-007
pub fn installed() {
    if read(INSTALL) == 0 {
        return;
    }
    #[cfg(nucleo)]
    flash::erase(LIST);
    for record in 0..PAGE / RECORD {
        let offset = record.wrapping_mul(RECORD);
        // SAFETY: the record lies in the page where the list was received.
        let words = [0, 1, 2, 3].map(|word| unsafe {
            core::ptr::read_volatile((STAGED.wrapping_add(offset) as *const u32).add(word))
        });
        let place = LIST.wrapping_add(offset);
        #[cfg(nucleo)]
        if words != [u32::MAX; 4] {
            flash::program(place, words);
        }
        #[cfg(not(nucleo))]
        for (word, value) in words.into_iter().enumerate() {
            // SAFETY: the record lies in the page where the first stage
            // looks for the list of the second place.
            unsafe { core::ptr::write_volatile((place as *mut u32).add(word), value) };
        }
    }
    write(INSTALL, 0);
}

/// For the first stage: leaves the system `number`, the number of this
/// start, where the board has a place for it.
// IMPLEMENTS: REQ-BOOT-010
pub fn number(number: u32) {
    if START != 0 {
        // SAFETY: this is the word of the device `start`; see the crate.
        unsafe { core::ptr::write_volatile(START as *mut u32, number) }
    }
}

/// The number of this start of the device: greater than that of every
/// start before it, also when the power failed in between, or zero if the
/// first stage could not keep one or the board has no place for it. The
/// task must have been given the device `start`.
// IMPLEMENTS: REQ-BOOT-010
pub fn this_start() -> u32 {
    if START == 0 {
        return 0;
    }
    // SAFETY: as in `number`.
    unsafe { core::ptr::read_volatile(START as *const u32) }
}

/// For the first stage: the version that the system wants tried and the
/// version that it has found to run well.
pub fn said() -> (u32, u32) {
    (read(WANTED), read(GOOD))
}

/// For the first stage: takes back what the system has left, and leaves
/// it the version that is on trial from now on, or zero.
pub fn tell(trial: u32) {
    write(WANTED, 0);
    write(GOOD, 0);
    write(TRIAL, trial);
}

/// The bytes of a record in the pages of the first stage.
const RECORD: usize = 16;

/// For the first stage: how many records each of its two pages holds.
pub const SLOTS: usize = KEPT_PAGE / RECORD;

/// Where `slot` of `page` is, if there is such a slot.
fn place(page: usize, slot: usize) -> Option<usize> {
    let offset = page
        .wrapping_mul(KEPT_PAGE)
        .wrapping_add(slot.wrapping_mul(RECORD));
    (page < 2 && slot < SLOTS).then(|| KEPT.wrapping_add(offset))
}

/// For the first stage: the record in `slot` of `page`, or zeros if there
/// is no such slot.
pub fn record(page: usize, slot: usize) -> [u32; 4] {
    let Some(place) = place(page, slot) else {
        return [0; 4];
    };
    // SAFETY: the four words are in one of the pages; see the crate.
    [0, 1, 2, 3].map(|word| unsafe { core::ptr::read_volatile((place as *const u32).add(word)) })
}

/// For the first stage: writes `record` into `slot` of `page`, which
/// reads as erased.
pub fn write_record(page: usize, slot: usize, record: [u32; 4]) {
    let Some(place) = place(page, slot) else {
        return;
    };
    #[cfg(nucleo)]
    flash::program(place, record);
    #[cfg(not(nucleo))]
    for (word, value) in record.into_iter().enumerate() {
        // SAFETY: as in `record`.
        unsafe { core::ptr::write_volatile((place as *mut u32).add(word), value) };
    }
}

/// For the first stage: erases `page`.
pub fn erase_page(page: usize) {
    let Some(place) = place(page, 0) else {
        return;
    };
    #[cfg(nucleo)]
    flash::erase(place);
    #[cfg(not(nucleo))]
    for word in 0..KEPT_PAGE / 4 {
        // SAFETY: as in `record`; `word` is inside the page.
        unsafe { core::ptr::write_volatile((place as *mut u32).add(word), u32::MAX) };
    }
}

/// For the first stage, when the flash reports a place that it cannot read:
/// whether to go on with what it read there. It does unless the place is
/// in the first stage itself. All else that the first stage reads from
/// flash counts only if its checksum or its signature fits.
// IMPLEMENTS: REQ-BOOT-008
#[cfg(nucleo)]
pub fn passed_over() -> bool {
    flash::unreadable().is_some_and(|place| place >= KEPT)
}

/// For the first stage, before it starts a system: has the flash report
/// to that system what it cannot read, also after a place in which the
/// first stage has read a bit that was corrected.
#[cfg(nucleo)]
pub use flash::report_again;

/// For the kernel image of a board: whether the first stage has something
/// to do before the next system runs, because the system that ends has
/// left it a word or was on trial.
pub fn pending() -> bool {
    [WANTED, GOOD, TRIAL, INSTALL]
        .into_iter()
        .any(|word| read(word) != 0)
}
