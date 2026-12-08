//! The machines and the scenarios: what the build script of the kernel
//! images (`build.rs`) and that of the tasks (`tasks/build.rs`) share, so
//! that both lay the same system out in the same memory.

use std::path::Path;
use std::{env, fs};

use dertos_config::{Device, Link, Machine, Memory, System};

/// A QEMU board: its target, what the generator has to know of the
/// machine, and what only the kernel image has to.
pub struct Board {
    target: &'static str,
    /// The machine with all of its flash. A system has the flash of one
    /// place: [`Board::place`].
    pub machine: Machine<'static>,
    /// A register of the machine and the bits to set in it, without which
    /// no task reaches the devices.
    pub gate: Option<(u32, u32)>,
}

/// A page of flash: the room for the list of the images of a system and
/// for its signature, and for the few words that are kept.
const PAGE: u32 = 4 * KIB;

/// What the first stage is linked into, at the start of the flash.
const FIRST: u32 = 2 * PAGE;

/// What each of the two places for a system has before the system
/// (ADR 0030): four pages, of which the last is for the list of the images
/// of the system and its signature. The others are, in the first place,
/// the first stage and then what it keeps; in the second place, the words
/// that a system leaves for the first stage, then the list of a system
/// that has been received and is not installed yet, then nothing.
const HEAD: u32 = 4 * PAGE;

/// The private key that signs the systems of the emulated boards, which
/// is no secret, in the directory of this file.
pub const KEY: &str = "test-key.toml";

impl Board {
    /// Where `place`, the first (0) or the second (1), begins and ends:
    /// each has half of the flash.
    fn half(&self, place: u32) -> (u32, u32) {
        let Memory { base, size } = self.machine.flash;
        let begin = base.saturating_add(place.saturating_mul(size / 2));
        (begin, begin.saturating_add(size / 2))
    }

    /// The machine as a system in `place` has it: with the flash of that
    /// place, after its head.
    pub fn place(&self, place: u32) -> Machine<'static> {
        let (begin, end) = self.half(place);
        let begin = begin.saturating_add(HEAD);
        let flash = memory(begin, end.saturating_sub(begin));
        Machine {
            flash,
            ..self.machine
        }
    }

    /// What the first stage is linked into: the start of the flash, and
    /// the RAM, which it leaves to the kernel that it starts.
    pub fn first(&self) -> Link {
        Link {
            flash: memory(self.machine.flash.base, FIRST),
            ram: self.machine.ram,
        }
    }

    /// Where the first stage keeps the oldest version that may start and
    /// the version on trial, a word each: after itself.
    pub fn kept(&self) -> u32 {
        self.machine.flash.base.saturating_add(FIRST)
    }

    /// Where the list of the images of the system in `place` is, and
    /// where the place ends. The signature of the list follows it.
    pub fn list(&self, place: u32) -> (u32, u32) {
        let (begin, end) = self.half(place);
        (begin.saturating_add(HEAD - PAGE), end)
    }

    /// Where the words are that a system leaves for the first stage.
    pub fn words(&self) -> u32 {
        self.half(1).0
    }

    /// Where the emulator puts the list and the signature of the system
    /// that the scenario `update` installs.
    pub fn staged(&self) -> u32 {
        self.words().saturating_add(PAGE)
    }
}

/// The emulated machines have no sleep states: the emulator waits in the
/// same way whatever it is told. For the scenarios each has two all the
/// same, so that what the kernel decides, and how the decision reaches the
/// board, is exercised. Waking is said to take one millisecond from the
/// first and five from the second. The numbers are chosen for the
/// scenarios and measured nowhere.
const SLEEPS: &[u32] = &[1_000, 5_000];

/// The flash of each machine.
const M33_FLASH: Memory = memory(0x1000_0000, 4 * MIB);
const M4_FLASH: Memory = memory(0x0000_0000, 4 * MIB);
// The `virt` machine has only RAM, at 0x80000000, where execution starts;
// the first part of it stands in for flash.
const RV32_FLASH: Memory = memory(0x8000_0000, MIB);

const BOARDS: &[Board] = &[
    // mps2-an505 (Cortex-M33). DeRTOS runs in the secure state, so these
    // are the secure aliases of the two static RAM blocks and of the first
    // UART. A peripheral protection controller stands before the UART: it
    // lets unprivileged code through only once the bit of the UART is set
    // in its register for that.
    Board {
        target: "thumbv8m.main-none-eabi",
        machine: Machine {
            flash: M33_FLASH,
            ram: memory(0x3800_0000, 2 * MIB),
            clock_hz: 20_000_000,
            devices: &[
                uart(0x5020_0000, 0x1000, 33),
                words(M33_FLASH),
                update(M33_FLASH),
            ],
            sleeps: SLEEPS,
        },
        gate: Some((0x5008_00C4, 1 << 5)),
    },
    // mps2-an386 (Cortex-M4).
    Board {
        target: "thumbv7em-none-eabi",
        machine: Machine {
            flash: M4_FLASH,
            ram: memory(0x2000_0000, 4 * MIB),
            clock_hz: 25_000_000,
            devices: &[
                uart(0x4000_4000, 0x1000, 1),
                words(M4_FLASH),
                update(M4_FLASH),
            ],
            sleeps: SLEEPS,
        },
        gate: None,
    },
    // virt (RV32).
    Board {
        target: "riscv32imac-unknown-none-elf",
        machine: Machine {
            flash: RV32_FLASH,
            ram: memory(0x8010_0000, MIB),
            clock_hz: 10_000_000,
            devices: &[
                uart(0x1000_0000, 0x100, 10),
                words(RV32_FLASH),
                update(RV32_FLASH),
            ],
            sleeps: SLEEPS,
        },
        gate: None,
    },
];

const KIB: u32 = 1 << 10;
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

/// The words that a system leaves for the first stage, as a device for
/// the task that speaks for the system: the first page of the second half
/// of `flash`. It works in every sleep state.
const fn words(flash: Memory) -> Device {
    Device {
        name: "words",
        registers: memory(flash.base.saturating_add(flash.size / 2), PAGE),
        line: None,
        depth: SLEEPS.len(),
    }
}

/// The same words together with all that a task needs to install a
/// system in the second place: the whole head of that place. A system has
/// this device or [`words`], not both.
const fn update(flash: Memory) -> Device {
    Device {
        name: "update",
        registers: memory(flash.base.saturating_add(flash.size / 2), HEAD),
        line: None,
        depth: SLEEPS.len(),
    }
}

/// The scenario in which a system is updated, and the system that it is
/// updated to. That one is built as a scenario, for the second place, and
/// runs only as part of the first.
pub const UPDATE: (&str, &str) = ("update", "updated");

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
    UPDATE.0,
    UPDATE.1,
];

/// The board that the target being built for runs on.
pub fn board() -> &'static Board {
    board_of(&env::var("TARGET").expect("cargo sets TARGET"))
}

/// The board that programs for `target` run on.
pub fn board_of(target: &str) -> &'static Board {
    let board = BOARDS.iter().find(|board| board.target == target);
    board.unwrap_or_else(|| panic!("no QEMU machine for target {target}"))
}

/// The system of `scenario`, whose description is in the directory
/// `systems`, laid out in the memory that `board` has for it: in the
/// first place, but for the system that an update brings. A build script
/// is run again when the description changes.
pub fn system(board: &Board, systems: &Path, scenario: &str) -> System {
    let machine = board.place(u32::from(scenario == UPDATE.1));
    let description = systems.join(format!("{scenario}.toml"));
    if env::var_os("OUT_DIR").is_some() {
        println!("cargo:rerun-if-changed={}", description.display());
    }
    fs::read_to_string(&description)
        .map_err(|error| error.to_string())
        .and_then(|text| System::new(&text, &machine))
        .unwrap_or_else(|error| panic!("{}: {error}", description.display()))
}
