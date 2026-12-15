//! Task `slave` of the reference application, the scenario `node`: the
//! task that has the UART, and answers the master on the line.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::modbus::serve;
use dertos_qemu_tasks::node::{KEEPER, MEASURER};

dertos_user::task!(main);

// TESTS: REQ-APP-001
fn main() -> ! {
    serve(KEEPER, MEASURER)
}
