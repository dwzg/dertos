//! Tells the library where the machine has its timer.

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
    let timer = devices.iter().find(|device| device.name == "timer");
    let timer = timer.expect("the machine has a timer");
    let constants = format!(
        "/// Where the registers of the timer are.\n\
         const BASE: usize = {:#x};\n\
         /// The interrupt line of the timer.\n\
         pub const LINE: u32 = {};\n",
        timer.registers.base,
        timer.line.expect("the timer has an interrupt")
    );
    fs::write(out.join("timer.rs"), constants).expect("the constants can be written");
}
