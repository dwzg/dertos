//! Task `meddler` of the scenario `irq`.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::survived;
use dertos_qemu_uart::send;

dertos_user::task!(main);

// TESTS: REQ-CFG-008
/// Writes to the UART, which its system has not given it, and is stopped:
/// the byte is not in the output.
fn main() -> ! {
    send(b'!');
    survived()
}
