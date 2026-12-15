//! Tells the library where the machine has the registers of the error
//! correction of its RAM.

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
    let out = PathBuf::from(env::var_os("OUT_DIR").expect("cargo sets OUT_DIR"));
    println!("cargo:rerun-if-changed=../layout.rs");

    let devices = &board.machine.devices;
    let ram = devices.iter().find(|device| device.name == "ram");
    let ram = ram.expect("the machine has an error correction of its RAM");
    let constants = format!(
        "/// Where the registers of the error correction are.\n\
         const BASE: usize = {:#x};\n",
        ram.registers.base
    );
    fs::write(out.join("ram.rs"), constants).expect("the constants can be written");
}
