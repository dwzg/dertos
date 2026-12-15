//! The machines and the scenarios: what the build script of the kernel
//! images (`build.rs`) and that of the tasks (`tasks/build.rs`) share, so
//! that both lay the same system out in the same memory.

use std::path::Path;
use std::{env, fs};

use dertos_config::{Device, Link, Machine, Memory, System};

/// A board: its name, its target, what the generator has to know of the
/// machine, and what only the kernel image has to.
pub struct Board {
    pub name: &'static str,
    target: &'static str,
    /// What the flash is divided by: the room for the list of the images
    /// of a system and for its signature, and for the few words that are
    /// kept. On a device it is what the flash erases at once.
    page: u32,
    /// The machine with all of its flash. A system has the flash of one
    /// place: [`Board::place`].
    pub machine: Machine<'static>,
    /// A register of the machine and the bits to set in it, without which
    /// no task reaches the devices.
    pub gate: Option<(u32, u32)>,
    /// The scenarios of this board alone, after those of every board: they
    /// need a device that only it has.
    pub own: &'static [&'static str],
}

/// The bytes that the first stage is linked into, at the start of the
/// flash: two pages of the emulated boards, one of the device.
const FIRST: u32 = 8 * KIB;

/// The pages that each of the two places for a system has before the
/// system (ADR 0030). The last is for the list of the images of the system
/// and its signature. The others are, in the first place, the first stage
/// and then the two pages in which it keeps its words (ADR 0037); in the
/// second place, the words that a system leaves for the first stage where
/// a board has no other place for them, then the list of a system that has
/// been received and is not installed yet, which the first stage installs
/// when asked, then nothing.
const HEAD: u32 = 4;

/// The private key that signs the systems of the emulated boards, which
/// is no secret, in the directory of this file.
pub const KEY: &str = "test-key.toml";

impl Board {
    /// The size of `count` pages.
    const fn pages(&self, count: u32) -> u32 {
        count.saturating_mul(self.page)
    }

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
        let begin = begin.saturating_add(self.pages(HEAD));
        let flash = memory(begin, end.saturating_sub(begin));
        Machine {
            flash,
            ..self.machine
        }
    }

    /// Where the head of `place` begins, and how many bytes it has.
    pub fn head(&self, place: u32) -> (u32, u32) {
        (self.half(place).0, self.pages(HEAD))
    }

    /// What the first stage is linked into: the start of the flash, and
    /// the RAM, which it leaves to the kernel that it starts.
    pub fn first(&self) -> Link {
        Link {
            flash: memory(self.machine.flash.base, FIRST),
            ram: self.machine.ram,
        }
    }

    /// What the programs `cut` and `delivered` are linked into, which the debug probe loads
    /// into the RAM of the device: the first 64 KiB are its flash.
    pub fn cut(&self) -> Link {
        let ram = self.machine.ram;
        let rest = ram.base.saturating_add(64 * KIB);
        Link {
            flash: memory(ram.base, 64 * KIB),
            ram: memory(rest, ram.size.saturating_sub(64 * KIB)),
        }
    }

    /// Where the first stage keeps the oldest version that may start and
    /// the version on trial, and how many bytes it has for them: from
    /// after itself to the list of the first place, in two pages of records
    /// (ADR 0037). The page of the first stage itself is not among them, so
    /// a chip can protect it against writing (ADR 0040).
    // IMPLEMENTS: REQ-BOOT-009
    pub fn kept(&self) -> (u32, u32) {
        let begin = self.machine.flash.base.saturating_add(FIRST);
        (begin, self.list(0).0.saturating_sub(begin))
    }

    /// Where the list of the images of the system in `place` is, and
    /// where the place ends. The signature of the list follows it.
    pub fn list(&self, place: u32) -> (u32, u32) {
        let (begin, end) = self.half(place);
        (begin.saturating_add(self.pages(HEAD - 1)), end)
    }

    /// Where the device's key is: the device `key`.
    pub fn key(&self) -> u32 {
        let key = self
            .machine
            .devices
            .iter()
            .find(|device| device.name == "key");
        key.map_or(0, |key| key.registers.base)
    }

    /// Where the first stage leaves the number of the start: the device
    /// `start`, or zero if the board has none.
    pub fn start(&self) -> u32 {
        let start = self
            .machine
            .devices
            .iter()
            .find(|device| device.name == "start");
        start.map_or(0, |start| start.registers.base)
    }

    /// Where the words are that a system leaves for the first stage: the
    /// device `words`.
    pub fn words(&self) -> u32 {
        let words = self
            .machine
            .devices
            .iter()
            .find(|device| device.name == "words");
        words.map_or(0, |words| words.registers.base)
    }

    /// Where the emulator puts the list and the signature of the system
    /// that the scenario `update` installs: the second page of the second
    /// place.
    pub fn staged(&self) -> u32 {
        self.half(1).0.saturating_add(self.pages(1))
    }

    /// The scenarios that are built for this board.
    pub fn scenarios(&self) -> impl Iterator<Item = &'static str> {
        SCENARIOS.iter().chain(self.own).copied()
    }
}

/// The emulated machines have no sleep states: the emulator waits in the
/// same way whatever it is told. For the scenarios each has two all the
/// same, so that what the kernel decides, and how the decision reaches the
/// board, is exercised. Waking is said to take one millisecond from the
/// first and five from the second. The numbers are chosen for the
/// scenarios and measured nowhere.
const SLEEPS: &[u32] = &[1_000, 5_000];

/// A page of the emulated machines, whose flash is plain memory.
const PAGE: u32 = 4 * KIB;

/// The flash of each machine.
const M33_FLASH: Memory = memory(0x1000_0000, 4 * MIB);
const M4_FLASH: Memory = memory(0x0000_0000, 4 * MIB);
// The `virt` machine has only RAM, at 0x80000000, where execution starts;
// the first part of it stands in for flash.
const RV32_FLASH: Memory = memory(0x8000_0000, MIB);
const NUCLEO_FLASH: Memory = memory(0x0800_0000, 2 * MIB);

const BOARDS: &[Board] = &[
    // mps2-an505 (Cortex-M33). DeRTOS runs in the secure state, so these
    // are the secure aliases of the two static RAM blocks and of the first
    // UART. A peripheral protection controller stands before the UART: it
    // lets unprivileged code through only once the bit of the UART is set
    // in its register for that.
    Board {
        name: "mps2-an505",
        target: "thumbv8m.main-none-eabi",
        page: PAGE,
        machine: Machine {
            flash: M33_FLASH,
            ram: memory(0x3800_0000, 2 * MIB),
            clock_hz: 20_000_000,
            devices: &[
                uart(0x5020_0000, 0x1000, 33),
                words(M33_FLASH, PAGE),
                key(M33_FLASH, PAGE),
            ],
            sleeps: SLEEPS,
        },
        gate: Some((0x5008_00C4, 1 << 5)),
        own: &[],
    },
    // mps2-an386 (Cortex-M4).
    Board {
        name: "mps2-an386",
        target: "thumbv7em-none-eabi",
        page: PAGE,
        machine: Machine {
            flash: M4_FLASH,
            ram: memory(0x2000_0000, 4 * MIB),
            clock_hz: 25_000_000,
            devices: &[
                uart(0x4000_4000, 0x1000, 1),
                words(M4_FLASH, PAGE),
                key(M4_FLASH, PAGE),
            ],
            sleeps: SLEEPS,
        },
        gate: None,
        own: &[],
    },
    // virt (RV32).
    Board {
        name: "riscv32-virt",
        target: "riscv32imac-unknown-none-elf",
        page: PAGE,
        machine: Machine {
            flash: RV32_FLASH,
            ram: memory(0x8010_0000, MIB),
            clock_hz: 10_000_000,
            devices: &[
                uart(0x1000_0000, 0x100, 10),
                words(RV32_FLASH, PAGE),
                key(RV32_FLASH, PAGE),
            ],
            sleeps: SLEEPS,
        },
        gate: None,
        own: &[],
    },
    // NUCLEO-U575ZI-Q (STM32U575, Cortex-M33): the part of its third static
    // RAM block that the chip can check and correct, once an option bit
    // says so (ADR 0045); the first stage clears it at every start. The
    // kernel image gives the processor 160 MHz; the kernel's
    // clock is the real-time clock, which counts the board's crystal of
    // 32 768 Hz and runs on in Stop. Its two sleep states, with the waking
    // times of the emulated boards, which the chip beats, are the Sleep
    // mode with the flash powered down and Stop 2 (ADR 0036). Its flash
    // erases 8 KiB at once, and the first stage keeps its words there
    // with a driver of its own (ADR 0037). The words that a system leaves
    // for the first stage are in the backup registers of the chip, which
    // a reset leaves as they are. The UART is the one that the debug
    // probe of the board
    // passes on to its USB port. The independent watchdog has a clock of
    // its own and runs in every sleep state, as the chip leaves the
    // factory (ADR 0034).
    Board {
        name: "nucleo-u575",
        target: "thumbv8m.main-none-eabi",
        page: 8 * KIB,
        machine: Machine {
            flash: NUCLEO_FLASH,
            ram: memory(0x2004_0000, 256 * KIB),
            clock_hz: 32_768,
            devices: &[
                uart(0x4001_3800, 0x400, 61),
                key(NUCLEO_FLASH, 8 * KIB),
                Device {
                    name: "words",
                    registers: memory(0x4600_7D00, 32),
                    line: None,
                    depth: SLEEPS.len(),
                },
                // The backup registers after those of the words, the first
                // of which holds the number of this start (ADR 0048).
                Device {
                    name: "start",
                    registers: memory(0x4600_7D20, 32),
                    line: None,
                    depth: SLEEPS.len(),
                },
                Device {
                    name: "watchdog",
                    registers: memory(0x4000_3000, 0x400),
                    line: None,
                    depth: SLEEPS.len(),
                },
                // The first I2C bus, to which a temperature and humidity
                // sensor is wired (ADR 0035); the board sets it up. It
                // works in the first sleep state, as the UART does.
                Device {
                    name: "i2c",
                    registers: memory(0x4000_5400, 0x400),
                    line: None,
                    depth: 1,
                },
                // The first low-power timer, which the board has count the
                // oscillator of the watchdog, in every sleep state (ADR
                // 0039).
                Device {
                    name: "counter",
                    registers: memory(0x4600_4400, 0x400),
                    line: None,
                    depth: SLEEPS.len(),
                },
                // The line of the supply monitor (ADR 0042), not the
                // monitor itself, which the board sets up. It works in
                // every sleep state.
                Device {
                    name: "supply",
                    registers: memory(0x4602_2000, 32),
                    line: Some(1),
                    depth: SLEEPS.len(),
                },
                // The registers with which the error correction of that RAM
                // is paused, so that a fault can be planted to try it (ADR
                // 0045).
                Device {
                    name: "ram",
                    registers: memory(0x4002_6080, 0x40),
                    line: None,
                    depth: SLEEPS.len(),
                },
                // One of the basic timers (TIM6), which the board only
                // gives its clock. Stop stops that.
                Device {
                    name: "timer",
                    registers: memory(0x4000_1000, 0x400),
                    line: Some(49),
                    depth: 1,
                },
            ],
            sleeps: SLEEPS,
        },
        gate: None,
        own: NUCLEO,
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
const fn words(flash: Memory, page: u32) -> Device {
    Device {
        name: "words",
        registers: memory(flash.base.saturating_add(flash.size / 2), page),
        line: None,
        depth: SLEEPS.len(),
    }
}

/// The page in which a device keeps its secret key, as a device for the
/// task that keeps it (ADR 0047): the third page of the second half of
/// `flash`, in the head of the second place, which no system's flash
/// covers and which an update leaves as it is. It is the task's to read
/// and write; the flash of a device refuses to be written that way, and
/// on the emulated boards a task could only change its own key. It works
/// in every sleep state.
const fn key(flash: Memory, page: u32) -> Device {
    let second = flash.base.saturating_add(flash.size / 2);
    Device {
        name: "key",
        registers: memory(second.saturating_add(page.saturating_mul(2)), page),
        line: None,
        depth: SLEEPS.len(),
    }
}

/// The key that `cargo xtask` puts where every board keeps its key, on the
/// emulated boards and on the device on the desk. Like the key that signs
/// their systems, it is no secret: a product puts a key of its own there,
/// one for each device, and never one from this repository.
pub const TEST_KEY: [u8; 32] = *b"DeRTOS test key; it is no secret";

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
    "keys",
    UPDATE.0,
    UPDATE.1,
];

/// The scenarios of the device alone: in two its watchdog is fed too late
/// and too early, and resets the chip (ADR 0034); in one the task that
/// feeds it compares its oscillator with the kernel's clock, until they do
/// not agree (ADR 0039); in one a task reads the sensor on its I2C bus (ADR
/// 0035); in one the interrupt of a timer finds its task waiting (ADR
/// 0032); in one the supply is said to fall (ADR 0042); in one a task
/// plants wrong bits in its memory, which runs only where the chip checks
/// it, and so only on request (ADR 0045); in one a slave of Modbus RTU
/// answers `cargo xtask board` on the serial line (ADR 0048); and one is
/// the reference application, which does all of that together (ADR 0049).
const NUCLEO: &[&str] = &[
    BITTEN[0], BITTEN[1], "clocks", "sensor", "timer", "supply", "modbus", "node", PLANTED,
];

/// The scenario in which wrong bits are planted in memory that the chip
/// checks, and two in one word halt the system (ADR 0045).
pub const PLANTED: &str = "ram";

/// The scenarios that end when the watchdog resets the chip.
pub const BITTEN: &[&str] = &["watchdog", "window"];

/// What names the board to build for, where the target leaves a choice.
pub const CHOICE: &str = "DERTOS_BOARD";

/// The board that is being built for: the one that the environment names,
/// or else the emulated machine of the target.
pub fn board() -> &'static Board {
    println!("cargo:rerun-if-env-changed={CHOICE}");
    let target = env::var("TARGET").expect("cargo sets TARGET");
    let board = match env::var(CHOICE) {
        Ok(name) => board_of(&name),
        Err(_) => BOARDS.iter().find(|board| board.target == target),
    };
    board
        .filter(|board| board.target == target)
        .unwrap_or_else(|| panic!("no board for target {target}"))
}

/// The board of that name.
pub fn board_of(name: &str) -> Option<&'static Board> {
    BOARDS.iter().find(|board| board.name == name)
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
