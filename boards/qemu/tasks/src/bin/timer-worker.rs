//! Task `worker` of the scenario `timer`: computes, and is interrupted.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::{check, sleep_until_ms};
use dertos_user::stop;

dertos_user::task!(main);

/// A shift register of twenty bits whose feedback, at bits 20 and 17, makes
/// it pass through every value but zero before it comes back to the first.
const FEEDBACK: u32 = 1 << 19 | 1 << 16;
const STEPS: u32 = (1 << 20) - 1;

// TESTS: REQ-CTX-001
/// Sleeps until 10 ms, and then computes for longer than the 5.5 ms after
/// which the interrupt comes, without asking the kernel for anything. A
/// register that the interrupt changed would spoil the result.
fn main() -> ! {
    sleep_until_ms(10);
    let first = 1;
    let mut value = first;
    for _ in 0..STEPS {
        let back = if value & 1 == 0 { 0 } else { FEEDBACK };
        value = value >> 1 ^ back;
    }
    check(value == first);
    stop()
}
