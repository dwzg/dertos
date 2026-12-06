//! Makes the linker script `task.x` available to the programs that link a
//! DeRTOS task.

#![allow(
    clippy::expect_used,
    reason = "runs while building, not on the device; a failure stops the build with a message"
)]

use std::path::PathBuf;
use std::{env, fs};

fn main() {
    let out = PathBuf::from(env::var_os("OUT_DIR").expect("cargo sets OUT_DIR"));
    fs::copy("task.x", out.join("task.x")).expect("task.x can be copied");
    println!("cargo:rustc-link-search={}", out.display());
    println!("cargo:rerun-if-changed=task.x");
}
