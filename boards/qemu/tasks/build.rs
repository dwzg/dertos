//! Links each task of each scenario into the memory that the scenario's
//! system gives it, with the linker script for tasks.

#![allow(
    clippy::expect_used,
    clippy::panic,
    reason = "runs while building, not on the device; a failure stops the build with a message"
)]

use std::path::{Path, PathBuf};
use std::{env, fs};

#[path = "../layout.rs"]
#[allow(
    dead_code,
    reason = "shared with the build script of the kernel images"
)]
mod layout;

/// For the scenario `keys`: two messages, each with the tag that the task
/// `asker` must get for it, and the tag of the first if another task had
/// said it, made here with the key that the boards are given. The task
/// then compares and computes nothing, which takes a millisecond on the
/// device and none in an emulator.
fn tagged(names: &[String]) -> String {
    let number = |name: &str| {
        let found = names.iter().position(|named| named == name);
        found.expect("the scenario `keys` has the task")
    };
    let key = dertos_core::hmac::keyed(&dertos_qemu_keys::TEST);
    let tag = |from, message| dertos_qemu_keys::tag(&key, from, message);
    let said: [[u32; 4]; 2] = [
        [0x0123_4567, 0x89AB_CDEF, 0, 1],
        [0x0123_4567, 0x89AB_CDEF, 0, 2],
    ];
    let tagged = said.map(|message| (message, tag(number("asker"), message)));
    let other = tag(number("snoops"), said[0]);
    format!(
        "/// Two messages, each with the tag that the asker must get for it.\n\
         pub const TAGGED: [([u32; 4], [u32; 4]); 2] = {tagged:?};\n\
         /// The tag of the first message, had the snoop said it.\n\
         pub const NOT_OWN: [u32; 4] = {other:?};\n"
    )
}

fn main() {
    let board = layout::board();
    // The scenarios of one board alone are binaries that only the feature
    // `device` builds (`Cargo.toml`), which `cargo xtask` turns on for that
    // board.
    let device = env::var_os("CARGO_FEATURE_DEVICE").is_some();
    assert!(
        device != board.own.is_empty(),
        "the feature `device` is for the board with scenarios of its own, and for no other"
    );
    let out = PathBuf::from(env::var_os("OUT_DIR").expect("cargo sets OUT_DIR"));
    println!("cargo:rerun-if-changed=../layout.rs");

    for scenario in board.scenarios() {
        let system = layout::system(board, Path::new("../systems"), scenario);
        // The number of each task under its name, for tasks that name
        // each other.
        let number = |(tid, name): (usize, &String)| {
            let constant = name.to_uppercase();
            format!("/// Task `{name}`.\npub const {constant}: usize = {tid};\n")
        };
        let mut numbers: String = system.names.iter().enumerate().map(number).collect();
        if scenario == "keys" {
            numbers += &tagged(&system.names);
        }
        fs::write(out.join(format!("{scenario}.rs")), numbers)
            .expect("the numbers of the tasks can be written");
        // The linker script for tasks includes `memory.x`: the code region
        // and the data region of the task, and nothing else.
        for (name, link) in system.names.iter().zip(&system.links) {
            let program = format!("{scenario}-{name}");
            let dir = out.join(&program);
            fs::create_dir_all(&dir).expect("a directory can be created");
            fs::write(dir.join("memory.x"), link.to_string())
                .expect("the memory layout can be written");
            println!("cargo:rustc-link-arg-bin={program}=-L{}", dir.display());
        }
    }
    println!("cargo:rustc-link-arg-bins=-Ttask.x");
    println!("cargo:rustc-link-arg-bins=--nmagic");
    println!("cargo:rustc-env=CLOCK_HZ={}", board.machine.clock_hz);
}
