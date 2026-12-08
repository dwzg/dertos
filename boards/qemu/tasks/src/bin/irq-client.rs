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
/// The lines are short, and the second comes ten milliseconds after the
/// first. On a real machine a byte takes its time on the wire and three
/// kernel entries: sixteen bytes took about a millisecond on the first
/// device (ADR 0032). So each line is out well within a millisecond on
/// every machine, and the times that are printed are the same.
fn main() -> ! {
    print(*b"irq\n", 4);
    sleep_until_ms(10);
    print(*b"ok\n\0", 3);
    stop()
}

/// Has the driver print the bytes of `text` that are not zero, of which
/// there are `count`.
fn print(text: [u8; 4], count: u32) {
    let message = [u32::from_le_bytes(text), 0, 0, 0];
    check(send(DRIVER, message) == Some([count, 0, 0, 0]));
}
