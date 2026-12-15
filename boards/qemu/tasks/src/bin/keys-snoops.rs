//! Task `snoops` of the scenario `keys`.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_keys::key;
use dertos_qemu_tasks::keys::SLOT;
use dertos_qemu_tasks::{sleep_until_ms, survived};

dertos_user::task!(main);

// TESTS: REQ-KEY-001
/// Reads the page of the key, which its system has not given it, and is
/// stopped. It waits for half a slot first, when the others wait too.
fn main() -> ! {
    sleep_until_ms(SLOT / 2);
    let _ = key();
    survived()
}
