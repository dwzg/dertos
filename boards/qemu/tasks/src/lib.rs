//! What the tasks of the scenarios have in common.
//!
//! Each task of each scenario is a program in `src/bin`, named
//! `<scenario>-<task>`: linked on its own into the memory that the
//! scenario's system (`../systems`) gives it, and started by the kernel
//! image of the scenario.

#![no_std]
#![forbid(unsafe_code)]
#![cfg(any(target_arch = "arm", target_arch = "riscv32"))]

use dertos_user::{sleep_until, stop};

/// Clock ticks per millisecond; the clock rate differs between machines.
const TICKS_PER_MS: u64 = match u64::from_str_radix(env!("CLOCK_HZ"), 10) {
    Ok(hz) => hz / 1000,
    Err(_) => panic!("CLOCK_HZ is a number"),
};

/// Sleeps until the kernel's time reaches `ms` milliseconds.
pub fn sleep_until_ms(ms: u64) {
    sleep_until(ms.saturating_mul(TICKS_PER_MS));
}

/// Sleeps until the end of each of `rounds` periods of `period_ms`
/// milliseconds, then stops.
pub fn periodic(period_ms: u64, rounds: u64) -> ! {
    for round in 1..=rounds {
        sleep_until_ms(round.saturating_mul(period_ms));
    }
    stop()
}

/// What a task that does nothing wrong does: sleeps twice and stops.
pub fn survive() -> ! {
    periodic(10, 2)
}

/// What a misbehaving task does if nothing stopped it: it shows up in the
/// output, a second later.
pub fn survived() -> ! {
    periodic(1000, 1)
}
