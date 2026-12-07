//! Task `usurper` of the scenario `irq`.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::survived;
use dertos_qemu_uart::LINE;
use dertos_user::enable;

dertos_user::task!(main);

// TESTS: REQ-IRQ-002
/// Lets the interrupt of the UART through, which belongs to the driver,
/// and is stopped.
fn main() -> ! {
    enable(LINE);
    survived()
}
