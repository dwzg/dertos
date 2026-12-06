//! Scenario: scheduling by priority and time.
//!
//! Two periodic tasks of different priority run a few rounds and then stop,
//! while a background task computes and is preempted by them.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call"
)]
#![allow(
    clippy::arithmetic_side_effects,
    reason = "Overflow checks are on, so an overflow here fails the scenario"
)]

use core::hint::black_box;

use dertos_board_qemu::{Context, System, TICKS_PER_MS, stop};
use dertos_user::sleep_until;

// The tables of `systems/schedule.toml`: `TASKS`, `REGIONS` and `ENTRIES`.
include!(concat!(env!("OUT_DIR"), "/schedule/system.rs"));

static SYSTEM: System<{ TASKS.len() }> = System::new();

#[unsafe(no_mangle)]
extern "C" fn dertos_init() {
    // SAFETY: the reset code calls this once, before the first trap, and
    // the tables are the ones generated for this image.
    unsafe { SYSTEM.init(&TASKS, &REGIONS, ENTRIES) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn dertos_trap(code: u32, context: *mut Context) -> u32 {
    // SAFETY: only the trap handler calls this, with what `trap` requires.
    unsafe { SYSTEM.trap(code, context) }
}

// TESTS: REQ-SHL-001
// TESTS: REQ-CLK-001
// TESTS: REQ-PORT-001
/// The most urgent task: every 10 ms, three times.
extern "C" fn fast() -> ! {
    periodic(10 * TICKS_PER_MS, 3)
}

/// The less urgent task: every 25 ms, twice.
extern "C" fn slow() -> ! {
    periodic(25 * TICKS_PER_MS, 2)
}

// TESTS: REQ-CTX-001
/// The least urgent task: computes for longer than the other two take to
/// finish, so they preempt it at each of their wake-ups. A register that a
/// preemption failed to restore gives a wrong result; the task then sleeps
/// before it stops, which shows up in the output.
extern "C" fn background() -> ! {
    const EXPECTED: u32 = churn(CHURN_ROUNDS);
    for _ in 0..CHURN_REPEATS {
        if churn(black_box(CHURN_ROUNDS)) != EXPECTED {
            sleep_until(1000 * TICKS_PER_MS);
        }
    }
    stop()
}

const CHURN_ROUNDS: u32 = 1000;
const CHURN_REPEATS: u32 = 2000;

/// Mixes eight values `rounds` times and returns their sum. The values
/// occupy most of the processor's registers.
const fn churn(rounds: u32) -> u32 {
    let mut values = [1u32, 2, 3, 4, 5, 6, 7, 8];
    let mut round = 0;
    while round < rounds {
        let mut i = 0;
        while i < values.len() {
            let next = values[(i + 1) % values.len()];
            values[i] = (values[i] ^ next).rotate_left(5).wrapping_add(round);
            i += 1;
        }
        round += 1;
    }
    let mut sum = 0u32;
    let mut i = 0;
    while i < values.len() {
        sum = sum.wrapping_add(values[i]);
        i += 1;
    }
    sum
}

/// Sleeps until the end of each of `rounds` periods, then stops.
fn periodic(period: u64, rounds: u64) -> ! {
    for round in 1..=rounds {
        sleep_until(round * period);
    }
    stop()
}
