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

fn main() {
    let machine = &layout::board().machine;
    let out = PathBuf::from(env::var_os("OUT_DIR").expect("cargo sets OUT_DIR"));
    println!("cargo:rerun-if-changed=../layout.rs");

    for scenario in layout::SCENARIOS {
        let system = layout::system(machine, Path::new("../systems"), scenario);
        // The number of each task under its name, for tasks that name
        // each other.
        let number = |(tid, name): (usize, &String)| {
            let constant = name.to_uppercase();
            format!("/// Task `{name}`.\npub const {constant}: usize = {tid};\n")
        };
        let numbers: String = system.names.iter().enumerate().map(number).collect();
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
    println!("cargo:rustc-env=CLOCK_HZ={}", machine.clock_hz);
}
