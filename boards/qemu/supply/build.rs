//! Tells the library where the machine has the supply monitor's line.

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
    let supply = devices.iter().find(|device| device.name == "supply");
    let supply = supply.expect("the machine has a supply monitor");
    let constants = format!(
        "/// Where the registers of the line are.\n\
         const BASE: usize = {:#x};\n",
        supply.registers.base
    );
    fs::write(out.join("supply.rs"), constants).expect("the constants can be written");
}
