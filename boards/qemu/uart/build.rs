//! Tells the library where the machine has its UART.

#![allow(
    clippy::expect_used,
    clippy::panic,
    reason = "runs while building, not on the device; a failure stops the build with a message"
)]

use std::path::PathBuf;
use std::{env, fs};

#[path = "../layout.rs"]
#[allow(
    dead_code,
    reason = "shared with the build scripts that lay systems out"
)]
mod layout;

fn main() {
    let board = layout::board();
    println!("cargo:rustc-check-cfg=cfg(nucleo)");
    if board.name == "nucleo-u575" {
        println!("cargo:rustc-cfg=nucleo");
    }
    let machine = &board.machine;
    let out = PathBuf::from(env::var_os("OUT_DIR").expect("cargo sets OUT_DIR"));
    println!("cargo:rerun-if-changed=../layout.rs");

    let uart = machine.devices.iter().find(|device| device.name == "uart");
    let uart = uart.expect("the machine has a UART");
    let line = uart.line.expect("the UART has an interrupt");
    let constants = format!(
        "/// Where the registers of the UART are.\n\
         const BASE: usize = {:#x};\n\n\
         /// The interrupt line of the UART.\n\
         pub const LINE: u32 = {line};\n",
        uart.registers.base
    );
    fs::write(out.join("uart.rs"), constants).expect("the constants can be written");
}
