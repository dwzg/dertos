//! Tells the library where the machine has its I2C bus.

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
    let i2c = devices.iter().find(|device| device.name == "i2c");
    let i2c = i2c.expect("the machine has an I2C bus");
    let constants = format!(
        "/// Where the registers of the bus are.\n\
         const BASE: usize = {:#x};\n",
        i2c.registers.base
    );
    fs::write(out.join("i2c.rs"), constants).expect("the constants can be written");
}
