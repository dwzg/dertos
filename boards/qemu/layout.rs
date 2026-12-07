//! The machines and the scenarios: what the build script of the kernel
//! images (`build.rs`) and that of the tasks (`tasks/build.rs`) share, so
//! that both lay the same system out in the same memory.

use std::path::Path;
use std::{env, fs};

use dertos_config::{Device, Machine, Memory, System};

/// A QEMU board: its target, what the generator has to know of the
/// machine, and what only the kernel image has to.
pub struct Board {
    target: &'static str,
    pub machine: Machine<'static>,
    /// A register of the machine and the bits to set in it, without which
    /// no task reaches the devices.
    pub gate: Option<(u32, u32)>,
}

/// The emulated machines have no sleep states: the emulator waits in the
/// same way whatever it is told. For the scenarios each has two all the
/// same, so that what the kernel decides, and how the decision reaches the
/// board, is exercised. Waking is said to take one millisecond from the
/// first and five from the second. The numbers are chosen for the
/// scenarios and measured nowhere.
const SLEEPS: &[u32] = &[1_000, 5_000];

const BOARDS: &[Board] = &[
    // mps2-an505 (Cortex-M33). DeRTOS runs in the secure state, so these
    // are the secure aliases of the two static RAM blocks and of the first
    // UART. A peripheral protection controller stands before the UART: it
    // lets unprivileged code through only once the bit of the UART is set
    // in its register for that.
    Board {
        target: "thumbv8m.main-none-eabi",
        machine: Machine {
            flash: memory(0x1000_0000, 4 * MIB),
            ram: memory(0x3800_0000, 2 * MIB),
            clock_hz: 20_000_000,
            devices: &[uart(0x5020_0000, 0x1000, 33)],
            sleeps: SLEEPS,
        },
        gate: Some((0x5008_00C4, 1 << 5)),
    },
    // mps2-an386 (Cortex-M4).
    Board {
        target: "thumbv7em-none-eabi",
        machine: Machine {
            flash: memory(0x0000_0000, 4 * MIB),
            ram: memory(0x2000_0000, 4 * MIB),
            clock_hz: 25_000_000,
            devices: &[uart(0x4000_4000, 0x1000, 1)],
            sleeps: SLEEPS,
        },
        gate: None,
    },
    // virt (RV32). The machine has only RAM, at 0x80000000, where execution
    // starts; the first part of it stands in for flash.
    Board {
        target: "riscv32imac-unknown-none-elf",
        machine: Machine {
            flash: memory(0x8000_0000, MIB),
            ram: memory(0x8010_0000, MIB),
            clock_hz: 10_000_000,
            devices: &[uart(0x1000_0000, 0x100, 10)],
            sleeps: SLEEPS,
        },
        gate: None,
    },
];

const MIB: u32 = 1 << 20;

const fn memory(base: u32, size: u32) -> Memory {
    Memory { base, size }
}

/// The UART of a machine: where its registers are, and the interrupt line
/// that it raises when it has sent a byte. It is said to work in the first
/// sleep state and not in the second.
const fn uart(base: u32, size: u32, line: u32) -> Device {
    Device {
        name: "uart",
        registers: memory(base, size),
        line: Some(line),
        depth: 1,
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
    "sleep",
    "budget",
    "timeout",
    "image",
    "check",
    "selftest",
];

/// The board that the target being built for runs on.
pub fn board() -> &'static Board {
    let target = env::var("TARGET").expect("cargo sets TARGET");
    let board = BOARDS.iter().find(|board| board.target == target);
    board.unwrap_or_else(|| panic!("no QEMU machine for target {target}"))
}

/// The system of `scenario`, whose description is in the directory
/// `systems`, laid out in the memory of `machine`.
pub fn system(machine: &Machine, systems: &Path, scenario: &str) -> System {
    let description = systems.join(format!("{scenario}.toml"));
    println!("cargo:rerun-if-changed={}", description.display());
    fs::read_to_string(&description)
        .map_err(|error| error.to_string())
        .and_then(|text| System::new(&text, machine))
        .unwrap_or_else(|error| panic!("{}: {error}", description.display()))
}
