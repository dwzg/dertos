//! Task `client` of the scenario `irq`.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::irq::DRIVER;
use dertos_qemu_tasks::{check, sleep_until_ms};
use dertos_user::{send, stop};

dertos_user::task!(main);

// TESTS: REQ-IRQ-001
/// Has the driver print two lines, and is told how many bytes each had.
///
/// The lines are short, and each begins with a millisecond, when the system
/// has started and nothing else runs. On a real machine a byte takes its
/// time on the wire and three kernel entries: on the first device, at 160
/// MHz, about 180 microseconds (measured 2026-12-15). So a line of two
/// bytes is out well within its millisecond on every machine, and the times
/// that are printed are the same.
fn main() -> ! {
    for (begins_at, text) in [(5, *b"i\n\0\0"), (15, *b"k\n\0\0")] {
        sleep_until_ms(begins_at);
        print(text, 2);
    }
    stop()
}

/// Has the driver print the bytes of `text` that are not zero, of which
/// there are `count`.
fn print(text: [u8; 4], count: u32) {
    let message = [u32::from_le_bytes(text), 0, 0, 0];
    check(send(DRIVER, message) == Some([count, 0, 0, 0]));
}
