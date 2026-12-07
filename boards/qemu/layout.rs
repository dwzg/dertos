//! The machines and the scenarios: what the build script of the kernel
//! images (`build.rs`) and that of the tasks (`tasks/build.rs`) share, so
//! that both lay the same system out in the same memory.

use std::path::Path;
use std::{env, fs};

use dertos_config::{Device, Memory, System};

/// A QEMU machine: its target, its memory, the rate of the kernel clock in
/// Hz, and the devices that tasks can be given.
pub struct Machine {
    target: &'static str,
    flash: Memory,
    ram: Memory,
    pub clock_hz: u32,
    pub devices: &'static [Device],
    /// A register of the machine and the bits to set in it, without which
    /// no task reaches the devices.
    pub gate: Option<(u32, u32)>,
}

const MACHINES: &[Machine] = &[
    // mps2-an505 (Cortex-M33). DeRTOS runs in the secure state, so these
    // are the secure aliases of the two static RAM blocks and of the first
    // UART. A peripheral protection controller stands before the UART: it
    // lets unprivileged code through only once the bit of the UART is set
    // in its register for that.
    Machine {
        target: "thumbv8m.main-none-eabi",
        flash: memory(0x1000_0000, 4 * MIB),
        ram: memory(0x3800_0000, 2 * MIB),
        clock_hz: 20_000_000,
        devices: &[uart(0x5020_0000, 0x1000, 33)],
        gate: Some((0x5008_00C4, 1 << 5)),
    },
    // mps2-an386 (Cortex-M4).
    Machine {
        target: "thumbv7em-none-eabi",
        flash: memory(0x0000_0000, 4 * MIB),
        ram: memory(0x2000_0000, 4 * MIB),
        clock_hz: 25_000_000,
        devices: &[uart(0x4000_4000, 0x1000, 1)],
        gate: None,
    },
    // virt (RV32). The machine has only RAM, at 0x80000000, where execution
    // starts; the first part of it stands in for flash.
    Machine {
        target: "riscv32imac-unknown-none-elf",
        flash: memory(0x8000_0000, MIB),
        ram: memory(0x8010_0000, MIB),
        clock_hz: 10_000_000,
        devices: &[uart(0x1000_0000, 0x100, 10)],
        gate: None,
    },
];

const MIB: u32 = 1 << 20;

const fn memory(base: u32, size: u32) -> Memory {
    Memory { base, size }
}

/// The UART of a machine: where its registers are, and the interrupt line
/// that it raises when it has sent a byte.
const fn uart(base: u32, size: u32, line: u32) -> Device {
    Device {
        name: "uart",
        registers: memory(base, size),
        line: Some(line),
    }
}

/// The scenarios: each has a system in `systems`, a kernel image of its
/// name, and a program `<scenario>-<task>` for each of its tasks.
pub const SCENARIOS: &[&str] = &[
    "schedule",
    "faults",
    "isolation",
    "ipc",
    "notify",
    "irq",
    "supervisor",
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
        .and_then(|text| System::new(&text, machine.flash, machine.ram, machine.devices))
        .unwrap_or_else(|error| panic!("{}: {error}", description.display()))
}
