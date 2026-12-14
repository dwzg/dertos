//! Sleeps as deep as the board can while no debug probe is there, and
//! leaves word of it (ADR 0036).
//!
//! The probe has the chip keep its clocks on in Stop, so a run that it
//! watches does not show that the chip stops them, nor that it wakes when
//! they were stopped. This program runs where the first stage does, with
//! the clocks and the sleep of the board. `cargo xtask board alone` starts
//! it, lets go of the chip and comes back for what it has left.
//!
//! It runs three times, and what the chip says of its last reset tells
//! which time it is:
//!
//! 1. It waits until the probe has let go. Then it turns the supply of the
//!    processor off (Standby), and with it whatever the probe has left
//!    behind. The watchdog ends that.
//! 2. It sets the board up as the kernel does, sleeps for a second, and
//!    takes the time from two counters of the crystal: the kernel's clock,
//!    and a timer that Stop 2 stops and any lighter sleep does not. The
//!    counter of the watchdog's oscillator must have run on meanwhile
//!    (ADR 0039). It leaves all three where a system leaves its words for the first stage, and
//!    resets the chip. If it never wakes, the watchdog does.
//! 3. It stays awake, so that the probe finds the chip.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call; registers of the chip; waiting for an interrupt"
)]

use core::arch::asm;
use core::ptr::{read_volatile, write_volatile};

use dertos_board_qemu::{CLOCK, CLOCK_HZ, awake, backup, prepare, sleep};
use dertos_qemu_counter as counter;
use dertos_qemu_update::{good, want};
use dertos_qemu_watchdog as watchdog;

/// What caused the last resets: the watchdog among others.
const RCC_CSR: usize = 0x4602_0CF4;
const BY_WATCHDOG: u32 = 1 << 29;

/// The power controller: how deep the deep sleep is, and whether the chip
/// has been in Standby, which it is told to forget.
const PWR_CR1: usize = 0x4602_0800;
const STANDBY: u32 = 0b100;
const PWR_SR: usize = 0x4602_0838;
const FORGET: u32 = 1;
const WAS_IN_STANDBY: u32 = 1 << 2;

/// The processor: whether it sleeps deeply, whether a debugger has it, and
/// where it is asked to reset the chip.
const SCB_SCR: usize = 0xE000_ED10;
const SLEEPDEEP: u32 = 1 << 2;
const DHCSR: usize = 0xE000_EDF0;
const HAS_DEBUGGER: u32 = 1;
const SCB_AIRCR: usize = 0xE000_ED0C;
const RESET: u32 = 0x05FA_0004;

/// What the chip keeps on in its deep sleeps for a debugger.
const DBGMCU_CR: usize = 0xE004_4004;

/// The crystal for other counters than the real-time clock, and for the
/// second low-power timer.
const RCC_BDCR: usize = 0x4602_0CF0;
const LSESYSEN: u32 = 1 << 7;
const LSESYSRDY: u32 = 1 << 11;
const RCC_CCIPR1: usize = 0x4602_0CE0;
const LPTIM2_ON_LSE: u32 = 0b11 << 18;
const RCC_APB1ENR2: usize = 0x4602_0CA0;
const LPTIM2EN: u32 = 1 << 5;

/// The second low-power timer: what it has reached and taken over, whether
/// it is on and counts, where it starts again, and its count of 16 bits.
const LPTIM2_ISR: usize = 0x4000_9400;
const LPTIM2_CR: usize = 0x4000_9410;
const LPTIM2_ARR: usize = 0x4000_9418;
const LPTIM2_CNT: usize = 0x4000_941C;
const TAKEN_OVER: u32 = 1 << 4;
const ON: u32 = 1;
const COUNTS: u32 = 1 << 2;

/// How long the watchdog waits, in thousandths of a second: in Standby,
/// and for the sleep of a second.
const IN_STANDBY: u16 = 500;
const IN_STOP: u16 = 4000;

/// The deepest of the board's sleep states.
const DEEPEST: usize = 2;

fn read(address: usize) -> u32 {
    // SAFETY: a register of the chip, and no memory.
    unsafe { read_volatile(address as *const u32) }
}

fn write(address: usize, value: u32) {
    // SAFETY: as in `read`; nothing else runs.
    unsafe { write_volatile(address as *mut u32, value) };
}

fn wait_for_interrupt() {
    // SAFETY: the processor waits. Interrupts are held back since the
    // reset, so one that is pending ends the wait and does nothing else.
    unsafe { asm!("dsb", "wfi", "isb", options(nostack)) };
}

// TESTS: REQ-SLP-005
// TESTS: REQ-WDG-002
#[unsafe(no_mangle)]
extern "C" fn dertos_init() {
    backup();
    if read(RCC_CSR) & BY_WATCHDOG == 0 {
        stand_by();
    }
    if read(PWR_SR) & WAS_IN_STANDBY != 0 {
        write(PWR_SR, FORGET);
        let (slept, counted, watchdogs) = stop();
        // The time asleep comes last: without it the run has failed. A
        // reset loses a word that is still on its way to the registers.
        good(u32::from(watchdogs) << 16 | counted);
        want(slept);
        // SAFETY: it only waits until what was written has arrived.
        unsafe { asm!("dsb", options(nostack)) };
        write(SCB_AIRCR, RESET);
    }
    loop {
        core::hint::spin_loop();
    }
}

/// Waits until the probe has let go, and a second more, and turns the
/// supply of the processor off until the watchdog resets the chip. An
/// alarm that has come, in whatever ran before, outlives a reset and keeps
/// the chip out of Standby: it is taken back.
fn stand_by() -> ! {
    prepare();
    while read(DHCSR) & HAS_DEBUGGER != 0 {}
    let mut clock = CLOCK;
    while clock.now() < CLOCK_HZ {}
    clock.set_alarm(None);
    watchdog::start(IN_STANDBY, 0);
    write(DBGMCU_CR, 0);
    write(PWR_CR1, read(PWR_CR1) | STANDBY);
    write(SCB_SCR, read(SCB_SCR) | SLEEPDEEP);
    loop {
        wait_for_interrupt();
    }
}

/// Sleeps for a second as the kernel has the board sleep, and returns the
/// ticks of the crystal that the kernel's clock and the low-power timer
/// have counted meanwhile, and the thousandths of a second that the counter
/// of the watchdog's oscillator has.
fn stop() -> (u32, u32, u16) {
    watchdog::start(IN_STOP, 0);
    prepare();
    counter::start();
    write(RCC_BDCR, read(RCC_BDCR) | LSESYSEN);
    while read(RCC_BDCR) & LSESYSRDY == 0 {}
    write(RCC_CCIPR1, read(RCC_CCIPR1) | LPTIM2_ON_LSE);
    write(RCC_APB1ENR2, read(RCC_APB1ENR2) | LPTIM2EN);
    write(LPTIM2_CR, ON);
    write(LPTIM2_ARR, 0xFFFF);
    while read(LPTIM2_ISR) & TAKEN_OVER == 0 {}
    write(LPTIM2_CR, ON | COUNTS);
    // Only a timer that has been seen to count shows by standing still
    // that it was stopped.
    while counted() == 0 || counter::count() == 0 {}

    let mut clock = CLOCK;
    let (begun, count, first) = (clock.now(), counted(), counter::count());
    clock.set_alarm(Some(begun.saturating_add(CLOCK_HZ)));
    sleep(DEEPEST);
    wait_for_interrupt();
    let (ended, counts, last) = (clock.now(), counted(), counter::count());
    awake();
    let slept = u32::try_from(ended.saturating_sub(begun)).unwrap_or(u32::MAX);
    let counts = counts.wrapping_sub(count) & 0xFFFF;
    (slept, counts, last.wrapping_sub(first))
}

/// What the low-power timer has counted. It counts another clock than the
/// processor's, so two readings that agree are taken.
fn counted() -> u32 {
    loop {
        let count = read(LPTIM2_CNT);
        if count == read(LPTIM2_CNT) {
            return count;
        }
    }
}

/// Nothing is let through to come here but a fault, after which the
/// watchdog resets the chip, if it runs.
#[unsafe(no_mangle)]
extern "C" fn dertos_trap(_code: u32, _context: *mut u32) -> u32 {
    loop {
        core::hint::spin_loop();
    }
}
