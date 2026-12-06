//! Selects the memory layout and clock rate of the machine the target runs
//! on, and links with the DeRTOS linker script.

#![allow(
    clippy::expect_used,
    clippy::panic,
    reason = "runs while building, not on the device; a failure stops the build with a message"
)]

use std::path::PathBuf;
use std::{env, fs};

/// For each target: the memory layout and the rate of the kernel clock in Hz.
const MACHINES: &[(&str, &str, &str)] = &[
    ("thumbv8m.main-none-eabi", "memory-an505.x", "20000000"),
    ("thumbv7em-none-eabi", "memory-an386.x", "25000000"),
    ("riscv32imac-unknown-none-elf", "memory-virt.x", "10000000"),
];

fn main() {
    let target = env::var("TARGET").expect("cargo sets TARGET");
    let (_, memory, clock_hz) = MACHINES
        .iter()
        .find(|(machine_target, ..)| *machine_target == target)
        .unwrap_or_else(|| panic!("no QEMU machine for target {target}"));

    let out = PathBuf::from(env::var_os("OUT_DIR").expect("cargo sets OUT_DIR"));
    fs::copy(memory, out.join("memory.x")).expect("memory layout can be copied");
    println!("cargo:rustc-link-search={}", out.display());
    println!("cargo:rustc-link-arg=-Tlink.x");
    println!("cargo:rustc-link-arg=--nmagic");
    println!("cargo:rustc-env=CLOCK_HZ={clock_hz}");
    for (_, memory, _) in MACHINES {
        println!("cargo:rerun-if-changed={memory}");
    }
}
