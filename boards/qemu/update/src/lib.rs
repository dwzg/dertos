//! The words through which a system of the QEMU machines and their first
//! stage tell each other of updates (ADR 0030).
//!
//! They are four words in memory that keeps what is written to it when
//! the machine is reset, as flash does. The system writes the version
//! that it wants tried and the version that it has found to run well. The
//! first stage takes both back at every start and writes the version that
//! is on trial. The fourth word is for the systems of the scenario
//! `update`, which count their starts in it. The same scenario installs a
//! system: the emulator has put the images where they belong, and the list
//! of them with its signature next to the words, as if the system had
//! received both; [`install`] writes the list to where the first stage
//! looks for it.
//!
//! A task contains no unsafe code (ADR 0014), and memory at an address is
//! not reached without. So this library does it for the task, behind
//! functions that are safe to call: on the machine that it is built for,
//! the addresses that it reads and writes are these words and pages, and
//! no memory of any program. The kernel stops a task that calls them
//! without having been given the device `words` or `update`. The first
//! stage and the kernel image of a board use the same functions.

#![no_std]
#![allow(
    unsafe_code,
    reason = "Words at an address are read and written through a pointer"
)]
#![cfg(any(target_arch = "arm", target_arch = "riscv32"))]

// `WORDS`, `STAGED` and `LIST`.
include!(concat!(env!("OUT_DIR"), "/update.rs"));

/// The words, in their order.
const WANTED: usize = 0;
const GOOD: usize = 1;
const TRIAL: usize = 2;
const STARTS: usize = 3;

/// The words of a page: that many are copied when a list is installed,
/// which is more than a list and its signature take.
const PAGE: usize = 1024;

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

/// Writes the list of the system that was received, and its signature, to
/// where the first stage looks for the list of the second place. For a
/// task that has the device `update`.
pub fn install() {
    let (staged, list) = (STAGED as *const u32, LIST as *mut u32);
    for word in 0..PAGE {
        // SAFETY: both are pages of the device `update`, and `word` is
        // inside a page.
        unsafe {
            core::ptr::write_volatile(list.add(word), core::ptr::read_volatile(staged.add(word)))
        };
    }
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

/// For the kernel image of a board: whether the first stage has something
/// to do before the next system runs, because the system that ends has
/// left it a word or was on trial.
pub fn pending() -> bool {
    read(WANTED) != 0 || read(GOOD) != 0 || read(TRIAL) != 0
}
