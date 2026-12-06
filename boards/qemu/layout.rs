//! The machines and the scenarios: what the build script of the kernel
//! images (`build.rs`) and that of the tasks (`tasks/build.rs`) share, so
//! that both lay the same system out in the same memory.

use std::path::Path;
use std::{env, fs};

use dertos_config::{Memory, System};

/// A QEMU machine: its target, its memory, and the rate of the kernel clock
/// in Hz.
pub struct Machine {
    target: &'static str,
    flash: Memory,
    ram: Memory,
    pub clock_hz: u32,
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

/// The scenarios: each has a system in `systems`, a kernel image of its
/// name, and a program `<scenario>-<task>` for each of its tasks.
pub const SCENARIOS: &[&str] = &[
    "schedule",
    "faults",
    "isolation",
    "ipc",
    "notify",
    "selftest",
];

/// The machine that the target being built for runs on.
pub fn machine() -> &'static Machine {
    let target = env::var("TARGET").expect("cargo sets TARGET");
    let machine = MACHINES.iter().find(|machine| machine.target == target);
    machine.unwrap_or_else(|| panic!("no QEMU machine for target {target}"))
}

/// The system of `scenario`, whose description is in the directory
/// `systems`, laid out in the memory of `machine`.
pub fn system(machine: &Machine, systems: &Path, scenario: &str) -> System {
    let description = systems.join(format!("{scenario}.toml"));
    println!("cargo:rerun-if-changed={}", description.display());
    fs::read_to_string(&description)
        .map_err(|error| error.to_string())
        .and_then(|text| System::new(&text, machine.flash, machine.ram))
        .unwrap_or_else(|error| panic!("{}: {error}", description.display()))
}
