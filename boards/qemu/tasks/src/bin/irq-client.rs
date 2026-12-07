//! Task `client` of the scenario `irq`.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::check;
use dertos_qemu_tasks::irq::DRIVER;
use dertos_user::{send, stop};

dertos_user::task!(main);

// TESTS: REQ-IRQ-001
/// Has the driver print two lines, and is told how many bytes each had.
fn main() -> ! {
    let lines = [
        (*b"interrupts\n\0\0\0\0\0", 11),
        (*b"work\n\0\0\0\0\0\0\0\0\0\0\0", 5),
    ];
    for (text, count) in lines {
        let mut message = [0; 4];
        for (word, bytes) in message.iter_mut().zip(text.as_chunks::<4>().0) {
            *word = u32::from_le_bytes(*bytes);
        }
        check(send(DRIVER, message) == Some([count, 0, 0, 0]));
    }
    stop()
}
