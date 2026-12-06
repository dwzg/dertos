//! Lays out each scenario's system in the memory of the machine that the
//! target runs on, and links with the DeRTOS linker script.

#![allow(
    clippy::expect_used,
    clippy::panic,
    reason = "runs while building, not on the device; a failure stops the build with a message"
)]

use std::path::PathBuf;
use std::{env, fs};

use dertos_config::{Memory, System};

/// A QEMU machine: its target, its memory, and the rate of the kernel clock
/// in Hz.
struct Machine {
    target: &'static str,
    flash: Memory,
    ram: Memory,
    clock_hz: u32,
}

const MACHINES: &[Machine] = &[
    // mps2-an505 (Cortex-M33). DeRTOS runs in the secure state, so these
    // are the secure aliases of the two static RAM blocks.
    Machine {
        target: "thumbv8m.main-none-eabi",
        flash: memory(0x1000_0000, 4 * MIB),
        ram: memory(0x3800_0000, 2 * MIB),
        clock_hz: 20_000_000,
    },
    // mps2-an386 (Cortex-M4).
    Machine {
        target: "thumbv7em-none-eabi",
        flash: memory(0x0000_0000, 4 * MIB),
        ram: memory(0x2000_0000, 4 * MIB),
        clock_hz: 25_000_000,
    },
    // virt (RV32). The machine has only RAM, at 0x80000000, where execution
    // starts; the first part of it stands in for flash.
    Machine {
        target: "riscv32imac-unknown-none-elf",
        flash: memory(0x8000_0000, MIB),
        ram: memory(0x8010_0000, MIB),
        clock_hz: 10_000_000,
    },
];

const MIB: u32 = 1 << 20;

const fn memory(base: u32, size: u32) -> Memory {
    Memory { base, size }
}

/// The scenarios: each is a binary in `src/bin` with a system in `systems`.
const SCENARIOS: &[&str] = &["schedule", "faults", "isolation", "selftest"];

fn main() {
    let target = env::var("TARGET").expect("cargo sets TARGET");
    let machine = MACHINES
        .iter()
        .find(|machine| machine.target == target)
        .unwrap_or_else(|| panic!("no QEMU machine for target {target}"));
    let out = PathBuf::from(env::var_os("OUT_DIR").expect("cargo sets OUT_DIR"));

    for scenario in SCENARIOS {
        let description = format!("systems/{scenario}.toml");
        println!("cargo:rerun-if-changed={description}");
        let system = fs::read_to_string(&description)
            .map_err(|error| error.to_string())
            .and_then(|text| System::new(&text, machine.flash, machine.ram))
            .unwrap_or_else(|error| panic!("{description}: {error}"));

        // The scenario includes the tables. The linker script of the
        // architecture includes `memory.x`: the kernel gets the RAM that the
        // system leaves it, so nothing is linked into the memory of a task.
        let (flash, ram) = (machine.flash, system.kernel);
        let memory = format!(
            "MEMORY\n{{\n  FLASH (rx) : ORIGIN = {:#010x}, LENGTH = {:#x}\n  RAM (rw) : ORIGIN = {:#010x}, LENGTH = {:#x}\n}}\n",
            flash.base, flash.size, ram.base, ram.size
        );
        let dir = out.join(scenario);
        fs::create_dir_all(&dir).expect("a directory can be created");
        fs::write(dir.join("system.rs"), system.to_string()).expect("the tables can be written");
        fs::write(dir.join("memory.x"), memory).expect("the memory layout can be written");
        println!("cargo:rustc-link-arg-bin={scenario}=-L{}", dir.display());
    }
    println!("cargo:rustc-link-arg=-Tlink.x");
    println!("cargo:rustc-link-arg=--nmagic");
    println!("cargo:rustc-env=CLOCK_HZ={}", machine.clock_hz);
}
