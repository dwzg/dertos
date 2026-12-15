//! Task `slave` of the scenario `modbus`: the task that has the UART, and
//! answers the master on the line.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::modbus::{KEEPER, MEASURER, serve};

dertos_user::task!(main);

// TESTS: REQ-MOD-002
fn main() -> ! {
    serve(KEEPER, MEASURER)
}
