//! Lays out each scenario's system in the memory of the machine that the
//! target runs on, and links its kernel with the DeRTOS linker script. The
//! first stage is linked before all of them, and is told the key that it
//! trusts.

#![allow(
    clippy::expect_used,
    clippy::panic,
    reason = "runs while building, not on the device; a failure stops the build with a message"
)]

use std::path::{Path, PathBuf};
use std::{env, fs};

#[allow(
    dead_code,
    reason = "shared with the build scripts of the tasks and of what they link"
)]
mod layout;

fn main() {
    let board = layout::board();
    let machine = &board.machine;
    // The scenarios of one board alone are binaries that only the feature
    // `device` builds (`Cargo.toml`), which `cargo xtask` turns on for that
    // board.
    let device = env::var_os("CARGO_FEATURE_DEVICE").is_some();
    assert!(
        device != board.own.is_empty(),
        "the feature `device` is for the board with scenarios of its own, and for no other"
    );

    let out = PathBuf::from(env::var_os("OUT_DIR").expect("cargo sets OUT_DIR"));
    println!("cargo:rerun-if-changed=layout.rs");

    for scenario in board.scenarios() {
        let system = layout::system(board, Path::new("systems"), scenario);
        // The kernel image includes the tables. The linker script of the
        // architecture includes `memory.x`: the kernel gets the flash and
        // the RAM that the tasks leave it, so nothing of it is linked into
        // the memory of a task.
        let dir = out.join(scenario);
        fs::create_dir_all(&dir).expect("a directory can be created");
        fs::write(dir.join("system.rs"), system.to_string()).expect("the tables can be written");
        fs::write(dir.join("memory.x"), system.kernel.to_string())
            .expect("the memory layout can be written");
        println!("cargo:rustc-link-arg-bin={scenario}=-L{}", dir.display());
    }
    // The first stage: where it is linked, and what it has to know. In
    // each place it reads the list of a system and the signature after
    // it, and takes images from that place only.
    let dir = out.join("first");
    fs::create_dir_all(&dir).expect("a directory can be created");
    fs::write(dir.join("memory.x"), board.first().to_string())
        .expect("the memory layout can be written");
    println!("cargo:rustc-link-arg-bin=first=-L{}", dir.display());
    // The program that sleeps without the debug probe, which takes the
    // place of the first stage, and those that run in RAM: the one that cuts
    // off writes of flash, and the one that puts settings of the chip back.
    if device {
        println!("cargo:rustc-link-arg-bin=alone=-L{}", dir.display());
        let dir = out.join("cut");
        fs::create_dir_all(&dir).expect("a directory can be created");
        fs::write(dir.join("memory.x"), board.cut().to_string())
            .expect("the memory layout can be written");
        for program in ["cut", "delivered"] {
            println!("cargo:rustc-link-arg-bin={program}=-L{}", dir.display());
        }
    }
    println!("cargo:rerun-if-changed={}", layout::KEY);
    let key = fs::read_to_string(layout::KEY).expect("the key can be read");
    let (key, signature) = dertos_config::release::public(&key).expect("the key is a key");
    let first = format!(
        "/// The key that the signature of a system is checked with.\n\
         const KEY: [u8; 56] = {key:?};\n\
         /// The length of a signature for that key.\n\
         const SIGNATURE: u32 = {signature};\n\
         /// The two places for a system: where the list of its images is,\n\
         /// and where the place ends.\n\
         const PLACES: [(u32, u32); 2] = {:#x?};\n",
        [board.list(0), board.list(1)],
    );
    fs::write(out.join("first.rs"), first).expect("a file can be written");
    // What the kernel image has to know of the machine.
    let gate = match board.gate {
        Some((register, bits)) => format!("Some(({register:#x}, {bits:#x}))"),
        None => "None".to_owned(),
    };
    let gate = format!(
        "/// A register of the machine and what to write to it, without which no\n\
         /// task reaches the devices.\n\
         const GATE: Option<(usize, u32)> = {gate};\n"
    );
    fs::write(out.join("machine.rs"), gate).expect("a file can be written");
    // What only the device needs is compiled for it alone.
    println!("cargo:rustc-check-cfg=cfg(nucleo)");
    if board.name == "nucleo-u575" {
        println!("cargo:rustc-cfg=nucleo");
    }
    println!("cargo:rustc-link-arg=-Tlink.x");
    println!("cargo:rustc-link-arg=--nmagic");
    println!("cargo:rustc-env=CLOCK_HZ={}", machine.clock_hz);
}
