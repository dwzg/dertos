//! Task `driver` of the scenario `irq`: the most urgent task, which has
//! the UART.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::check;
use dertos_qemu_tasks::irq::{CLIENT, SENT};
use dertos_qemu_uart::{LINE, acknowledge, send};
use dertos_user::{Received, enable, receive, reply, stop};

dertos_user::task!(main);

// TESTS: REQ-IRQ-001
// TESTS: REQ-IRQ-002
// TESTS: REQ-IRQ-003
// TESTS: REQ-IRQ-004
// TESTS: REQ-CFG-008
// TESTS: REQ-PORT-002
/// Prints the bytes of two messages, and answers each with their number.
fn main() -> ! {
    for _ in 0..2 {
        let Received::Message { from, message } = receive() else {
            stop()
        };
        check(from == CLIENT);
        let mut count = 0u32;
        for word in message {
            for byte in word.to_le_bytes() {
                if byte != 0 {
                    print(byte);
                    count = count.saturating_add(1);
                }
            }
        }
        reply(from, [count, 0, 0, 0]);
    }
    // The kernel holds the interrupt back until the driver lets it through
    // again. After the first of two more bytes the driver does not, so the
    // second interrupts nothing: the kernel is entered once, not twice.
    send(b'.');
    send(b'\n');
    check(matches!(receive(), Received::Notifications(SENT)));
    stop()
}

/// Sends `byte` to the UART and waits until it is out.
fn print(byte: u8) {
    send(byte);
    // The interrupt of the UART is this notification, and no other.
    check(matches!(receive(), Received::Notifications(SENT)));
    // First the UART takes the interrupt back, then the kernel lets the
    // line through again: the other way round it would come at once.
    acknowledge();
    enable(LINE);
}
