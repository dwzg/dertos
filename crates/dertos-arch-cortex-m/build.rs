//! Makes the linker script `link.x` available to the crates that link a
//! DeRTOS image, and tells the code which generation of the architecture it
//! is built for.

#![allow(
    clippy::expect_used,
    clippy::panic,
    reason = "runs while building, not on the device; a failure stops the build with a message"
)]

use std::path::PathBuf;
use std::{env, fs};

fn main() {
    let out = PathBuf::from(env::var_os("OUT_DIR").expect("cargo sets OUT_DIR"));
    fs::copy("link.x", out.join("link.x")).expect("link.x can be copied");
    println!("cargo:rustc-link-search={}", out.display());
    println!("cargo:rerun-if-changed=link.x");

    // ARMv8-M (Cortex-M33) has another memory protection unit than ARMv7-M
    // (Cortex-M4), and the compiler offers nothing to tell them apart.
    println!("cargo:rustc-check-cfg=cfg(armv8m)");
    let target = env::var("TARGET").expect("cargo sets TARGET");
    if target.starts_with("thumbv8m") {
        println!("cargo:rustc-cfg=armv8m");
    }
}
