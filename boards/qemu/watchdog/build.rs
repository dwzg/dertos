//! Tells the library where the machine has its watchdog.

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
    let watchdog = devices.iter().find(|device| device.name == "watchdog");
    let watchdog = watchdog.expect("the machine has a watchdog");
    let constants = format!(
        "/// Where the registers of the watchdog are.\n\
         const BASE: usize = {:#x};\n",
        watchdog.registers.base
    );
    fs::write(out.join("watchdog.rs"), constants).expect("the constants can be written");
}
