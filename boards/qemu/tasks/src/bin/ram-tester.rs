//! Task `tester` of the scenario `ram`: plants one wrong bit in a word of
//! its memory, which the chip corrects, and then two in another, which halt
//! the system.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_ram::{plant, read};
use dertos_qemu_tasks::{check, sleep_until_ms, survived};

dertos_user::task!(main);

/// What the words hold, and the bits that are planted wrong in them.
const VALUE: u32 = 0x5A5A_5A5A;
const ONE: u32 = 1 << 7;
const TWO: u32 = 1 << 3 | 1 << 20;

// TESTS: REQ-RAM-001
fn main() -> ! {
    let mut words = [0; 2];
    // Each right after a wake-up, when no interrupt is due.
    sleep_until_ms(1);
    plant(&mut words[0], VALUE, ONE);
    check(read(&words[0]) == VALUE);
    sleep_until_ms(2);
    plant(&mut words[1], VALUE, TWO);
    read(&words[1]);
    survived()
}
