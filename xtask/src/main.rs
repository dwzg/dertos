//! Project automation for DeRTOS.
//!
//! Run `cargo xtask` for the list of commands. `cargo xtask ci` runs every
//! check; hosted CI, if any, only calls that.

#![allow(
    clippy::expect_used,
    reason = "a tool for the development machine; a failure stops it with a message"
)]

mod assurance;
mod branches;
mod certified;
mod compiler;
mod constructs;
mod deep;
mod device;
mod documents;
mod hoisted;
mod inject;
#[path = "../../boards/qemu/layout.rs"]
#[allow(
    clippy::panic,
    dead_code,
    reason = "shared with the build scripts of the boards, where a failure stops the build"
)]
mod layout;
mod modbus;
mod stack;
mod tasks;
mod trace;
mod twins;

use device::{DEVICE, Listener, PROBE_ENDS};
use std::collections::BTreeSet;
use std::error::Error;
use std::fs::File;
use std::io::{Read, Write};
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};
use std::{env, fs, thread};

type Result<T = ()> = std::result::Result<T, Box<dyn Error>>;

/// A check: its command name, a one-line description, and what it runs.
type Check = (&'static str, &'static str, fn() -> Result);

/// The checks that read the sources.
const SOURCES: &[Check] = &[
    ("fmt", "check source formatting", fmt),
    (
        "tools",
        "check that the tools are the pinned versions",
        assurance::tools,
    ),
    (
        "deny",
        "check licences, advisories and sources of dependencies",
        assurance::deny,
    ),
    ("lint", "run clippy with warnings as errors", lint),
    (
        "rustdoc",
        "build the API documentation without warnings",
        assurance::rustdoc,
    ),
    (
        "tasks",
        "check that the tasks contain no unsafe code",
        tasks::check,
    ),
    (
        "core-surface",
        "check what the core depends on",
        assurance::core_surface,
    ),
    ("trace", "check requirements traceability", trace::check),
    (
        "seeds",
        "check that every seeded fault of `deep` still applies to the code",
        deep::apply,
    ),
    (
        "documents",
        "check that every document in docs/ has a TL;DR and an ELI5",
        documents::check,
    ),
    (
        "constructs",
        "check that every construct of the language in the shipped code has a test",
        constructs::check,
    ),
];

/// The build of what runs on a board.
const BUILD: &[Check] = &[
    ("build", "build the kernel for every board", build),
    (
        "qualifiable",
        "check that the Arm programs build with the Rust of Ferrocene",
        || qualifiable(None),
    ),
];

/// The checks of what was built, the tests and the proofs.
const RUNS: &[Check] = &[
    (
        "size",
        "check that every image fits its flash budget",
        assurance::size,
    ),
    (
        "stack",
        "check that the kernel's stack has a bound that fits",
        || stack::check(None),
    ),
    (
        "certified",
        "check that the Arm programs use only what Ferrocene certifies of the library",
        || certified::check(None),
    ),
    (
        "hoisted",
        "check that no RISC-V program has a multiplication that the compiler gets wrong",
        hoisted::check,
    ),
    (
        "reproducible",
        "check that two builds give identical images",
        assurance::reproducible,
    ),
    ("test", "run host unit tests", test),
    (
        "coverage",
        "check how much of the code the host tests execute",
        assurance::coverage,
    ),
    ("miri", "run host unit tests under Miri", miri),
    ("kani", "model-check the architecture shell", kani),
    (
        "extract-check",
        "check that the extracted Lean code is current",
        extract_check,
    ),
    ("lean", "check all Lean proofs and audit their axioms", lean),
    ("qemu", "run every scenario on every board", qemu_all),
];

/// Every check, in the stages of `ci`. A stage begins when the one before
/// it has passed. The checks of a stage do not need each other, so they
/// run at the same time where `DERTOS_JOBS` allows it.
const STAGES: &[(&str, &[Check])] = &[
    ("sources", SOURCES),
    ("build", BUILD),
    ("images, tests and proofs", RUNS),
];

/// Every command that is a check: those of `ci`, then the parts of `deep`.
fn checks() -> impl Iterator<Item = &'static Check> {
    let stages = STAGES.iter().flat_map(|(_, checks)| *checks);
    stages.chain(deep::PARTS)
}

/// A board that the scenarios run on: the program that runs a system on
/// it, and the arguments that tell that program which machine it is.
struct Board {
    name: &'static str,
    target: &'static str,
    runner: &'static str,
    machine: &'static [&'static str],
}

/// The emulated machines. Every check runs on each of them.
const BOARDS: &[Board] = &[
    Board {
        name: "mps2-an505",
        target: "thumbv8m.main-none-eabi",
        runner: "qemu-system-arm",
        machine: &["-machine", "mps2-an505", "-cpu", "cortex-m33"],
    },
    Board {
        name: "mps2-an386",
        target: "thumbv7em-none-eabi",
        runner: "qemu-system-arm",
        machine: &["-machine", "mps2-an386", "-cpu", "cortex-m4"],
    },
    Board {
        name: "riscv32-virt",
        target: "riscv32imac-unknown-none-elf",
        runner: "qemu-system-riscv32",
        machine: &["-machine", "virt", "-bios", "none"],
    },
];

impl Board {
    /// The board as the build lays it out.
    fn laid_out(&self) -> &'static layout::Board {
        layout::board_of(self.name).expect("every board is laid out")
    }

    /// Where the build is told to put what it makes. The device has the
    /// target of an emulated machine, so it gets a directory of its own.
    fn target_dir(&self) -> PathBuf {
        let target = root().join("target");
        if self.name == DEVICE.name {
            target.join(self.name)
        } else {
            target
        }
    }

    /// Runs cargo with the arguments `command` on the crates that run on a
    /// board, for this board, and with the arguments `rest` at the end.
    fn cargo(&self, command: &[&str], rest: &[&str]) -> Result {
        let (dir, mut choice) = (self.target_dir(), Vec::new());
        let mut args = [command, DEVICE_CRATES, &["--target", self.target]].concat();
        if self.name == DEVICE.name {
            args.extend(["--target-dir", path_str(&dir)?]);
            args.extend(DEVICE_FEATURES);
            choice.push((layout::CHOICE, self.name));
        }
        args.extend(rest);
        run_with(&root(), "cargo", &args, &choice)
    }

    /// Where the build puts the programs.
    fn release(&self) -> PathBuf {
        self.target_dir().join(self.target).join("release")
    }
}

/// The crates that run on the boards. Each scenario is a kernel image, a
/// binary of the first, and a program `<scenario>-<task>` for each task of
/// its system in `SYSTEMS_DIR`, a binary of the second. Together they must
/// print the file of the scenario's name in `EXPECTED_DIR` on every board.
const BOARD_CRATE: &str = "dertos-board-qemu";
const BOARD_DIR: &str = "boards/qemu";
const TASKS_CRATE: &str = "dertos-qemu-tasks";
const DEVICE_CRATES: &[&str] = &["-p", BOARD_CRATE, "-p", TASKS_CRATE];
/// What builds the scenarios of the device alone (`layout::Board::own`).
const DEVICE_FEATURES: &[&str] = &[
    "--features",
    "dertos-board-qemu/device,dertos-qemu-tasks/device",
];
const SYSTEMS_DIR: &str = "boards/qemu/systems";
use layout::SCENARIOS;
const EXPECTED_DIR: &str = "boards/qemu/expected";

/// How long a scenario may run before it counts as hung. Most take a second
/// or two, because the emulated clock does not wait for real time; the
/// comparison with the model in `selftest` takes fifteen on a fast machine.
const QEMU_TIMEOUT: Duration = Duration::from_secs(120);

/// Crates whose host tests also run under Miri, which looks for undefined
/// behaviour.
const MIRI_TESTED: &[&str] = &[
    "-p",
    "dertos-core",
    "-p",
    "dertos-kernel",
    "-p",
    "dertos-arch-cortex-m",
    "-p",
    "dertos-arch-riscv32",
];

/// The nightly toolchain that runs Miri. Nothing that ships is built with it.
const MIRI_TOOLCHAIN: &str = "nightly-2026-12-06";

/// Crates with host tests and no unsafe code, so that Miri has nothing to
/// find: the generator of the static tables of a system, which also lists
/// and signs its images, what the first stage checks before it starts a
/// system, what a task makes of the bytes of the device's sensor, and the
/// tags of the task that keeps a key. Their tests sign, which hashes more than an interpreter does
/// in an hour.
const SAFE_TESTED: &[&str] = &[
    "-p",
    "dertos-config",
    "-p",
    "dertos-boot",
    "-p",
    "dertos-qemu-sht45",
    "-p",
    "dertos-qemu-keys",
    "-p",
    "dertos-modbus",
];

/// Other crates with host tests that Miri does not run: the reference model
/// has no unsafe code, and its hundreds of thousands of cases would take an
/// interpreter hours. No faults are seeded into these: they are tests, and
/// `dertos-constructs` is nothing but tests, with planted faults of its own.
const HOST_ONLY_TESTED: &[&str] = &[
    "-p",
    "dertos-model",
    "-p",
    "dertos-constructs",
    "-p",
    "xtask",
];

/// The crate Aeneas translates to Lean, and where the result goes.
const VERIFIED_CRATE: &str = "crates/dertos-core";
const EXTRACTED_DIR: &str = "proofs/DeRTOS/Extracted";

fn main() {
    let mut args = env::args().skip(1);
    let command = args.next().unwrap_or_default();
    let result = match (command.as_str(), args.next()) {
        ("ci", _) => ci(),
        ("deep", _) => stage("seeded and injected faults", deep::PARTS).map(drop),
        ("extract", _) => extract(&root().join(EXTRACTED_DIR)),
        ("qemu", Some(board)) if board != "--all" => qemu(&board),
        ("board", scenario) => device::check(scenario.as_deref()),
        ("inject", Some(board)) => inject::check(Some(&board)),
        ("stack", Some(board)) => stack::check(Some(&board)),
        ("qualifiable", Some(board)) => qualifiable(Some(&board)),
        ("certified", Some(board)) => certified::check(Some(&board)),
        ("certified-list", Some(file)) => certified::write_list(Path::new(&file)),
        ("compiler", _) => compiler::check(),
        ("branches", board) => branches::check(board.as_deref(), args.next().as_deref()),
        ("trace", Some(accept)) if accept == "accept" => trace::accept(),
        ("key", Some(file)) => key(Path::new(&file), args.next().as_deref()),
        (name, _) => match checks().find(|(check, ..)| *check == name) {
            Some((_, _, run)) => run(),
            None => {
                usage();
                return;
            }
        },
    };
    if let Err(error) = result {
        eprintln!("error: {error}");
        std::process::exit(1);
    }
}

fn usage() {
    println!("usage: cargo xtask <command>\n");
    println!("  {:<14} run every check below", "ci");
    for (stage, checks) in STAGES {
        println!("  {stage}:");
        for (name, about, _) in *checks {
            println!("  {name:<14} {about}");
        }
    }
    println!("  {:<14} run every scenario on one board", "qemu <board>");
    println!(
        "  {:<14} run on the {} what it can run, or one scenario",
        "board [scenario]", DEVICE.name
    );
    println!(
        "  {:<14} seed faults and check that each is caught (slow):",
        "deep"
    );
    for (name, about, _) in deep::PARTS {
        println!("  {name:<14} {about}");
    }
    println!(
        "  {:<14} change bits in the systems of one board",
        "inject <board>"
    );
    println!(
        "  {:<14} measure which way the branches of the core go in the scenarios (slow)",
        "branches [board [scenario]]"
    );
    println!(
        "  {:<14} build the pinned compiler from its source and run its own tests (slow)",
        "compiler"
    );
    println!(
        "  {:<14} write the list of what Ferrocene certifies of `core`, from a copy of the file of its release",
        "certified-list <file>"
    );
    println!(
        "  {:<14} record the traceability state as reviewed",
        "trace accept"
    );
    println!("  {:<14} regenerate the extracted Lean code", "extract");
    println!(
        "  {:<14} make a new private key that signs systems; tree is 5 to 9",
        "key <file> [tree]"
    );
    let boards: Vec<_> = BOARDS.iter().map(|board| board.name).collect();
    println!("\nboards: {}", boards.join(", "));
}

fn ci() -> Result {
    let mut seconds = Vec::new();
    for (name, checks) in STAGES {
        seconds.extend(stage(name, checks)?);
    }
    println!("\nAll checks passed. Seconds: {}.", seconds.join(", "));
    Ok(())
}

/// Where a check that a stage runs prints, until it has ended.
const STAGE_DIR: &str = "target/stage";

/// Runs the checks of a stage, as many at once as `jobs` says, and returns
/// how long each took. A check is a run of this program of its own, so
/// that what it prints stays in one piece: it goes to a file of
/// `STAGE_DIR`, and from there to the output when the check has ended.
fn stage(name: &str, checks: &[Check]) -> Result<Vec<String>> {
    println!("\n==== stage: {name} ====");
    let (start, dir) = (Instant::now(), root().join(STAGE_DIR));
    fs::create_dir_all(&dir)?;
    let seconds = each(checks, |_, (check, ..)| {
        let start = Instant::now();
        let printed = dir.join(check).with_extension("log");
        let file = File::create(&printed)?;
        let status = Command::new(env::current_exe()?)
            .arg(check)
            .stdout(file.try_clone()?)
            .stderr(file)
            .status()?;
        let seconds = start.elapsed().as_secs();
        println!(
            "\n== {check} ==\n{}",
            fs::read_to_string(printed)?.trim_end()
        );
        if status.success() {
            Ok(format!("{check} {seconds}"))
        } else {
            Err(format!("{check} failed").into())
        }
    })?;
    println!("\n==== stage: {name}: {} s ====", start.elapsed().as_secs());
    Ok(seconds)
}

fn fmt() -> Result {
    run(&root(), "cargo", &["fmt", "--all", "--check"])
}

/// Lints the host crates, then the code that only exists on each board.
fn lint() -> Result {
    let deny = ["--", "-D", "warnings"];
    let host = [&["clippy", "--all-targets"], &deny[..]].concat();
    run(&root(), "cargo", &host)?;
    let boards = BOARDS.iter().chain([&DEVICE]);
    boards
        .into_iter()
        .try_for_each(|board| board.cargo(&["clippy"], &deny))
}

fn build() -> Result {
    BOARDS.iter().chain([&DEVICE]).try_for_each(build_board)
}

/// Builds the first stage and every program of every scenario for `board`.
fn build_board(board: &Board) -> Result {
    board.cargo(&["build", "--release"], &["--config", EMIT])
}

/// The Rust from which the newest release of Ferrocene, a toolchain
/// qualified for safety-related use, is made (ADR 0033). A product that
/// needs a certificate for its compiler builds with Ferrocene, so the
/// programs of the Arm boards must build with this version too.
pub(crate) const FERROCENE_RUST: &str = "1.97.0";

/// Where `qualifiable` builds, apart from the build that is tested.
const QUALIFIABLE_DIR: &str = "target/qualifiable";

/// Builds every program of every Arm board, or of the one named, with
/// `FERROCENE_RUST`. Ferrocene qualifies no RISC-V target that we use.
fn qualifiable(name: Option<&str>) -> Result {
    let arm = BOARDS.iter().chain([&DEVICE]);
    let arm = arm.filter(|board| board.target.starts_with("thumb"));
    let mut built = Vec::new();
    for board in arm.filter(|board| name.is_none_or(|name| board.name == name)) {
        let dir = root().join(QUALIFIABLE_DIR).join(board.name);
        let rust = [
            "run",
            FERROCENE_RUST,
            "cargo",
            "build",
            "--release",
            "--ignore-rust-version",
        ];
        let place = ["--target", board.target, "--target-dir", path_str(&dir)?];
        let (choice, features) = if board.name == DEVICE.name {
            (vec![(layout::CHOICE, board.name)], DEVICE_FEATURES)
        } else {
            (Vec::new(), &[][..])
        };
        run_with(
            &root(),
            "rustup",
            &[&rust[..], DEVICE_CRATES, &place, features].concat(),
            &choice,
        )?;
        built.push(board.name);
    }
    if built.is_empty() {
        return Err(format!("no Arm board is named {}", name.unwrap_or_default()).into());
    }
    println!(
        "the programs of {} build with Rust {FERROCENE_RUST}",
        built.join(", ")
    );
    Ok(())
}

/// Makes the build write LLVM's code of every program beside it, which
/// `hoisted` reads. It is added to the flags of the build, which stay as
/// they are.
const EMIT: &str = "target.'cfg(target_os = \"none\")'.rustflags=[\"--emit=llvm-ir\"]";

fn test() -> Result {
    run(
        &root(),
        "cargo",
        &[&["test"], MIRI_TESTED, SAFE_TESTED, HOST_ONLY_TESTED].concat(),
    )
}

fn miri() -> Result {
    let args = [
        &["run", MIRI_TOOLCHAIN, "cargo", "miri", "test"],
        MIRI_TESTED,
    ]
    .concat();
    run(&root(), "rustup", &args)
}

/// Model-checks the pure functions of the shell, and the core against its
/// reference model: four harnesses side by side, which the short form of
/// the output allows. The largest harness needs 5 GiB of memory, so a
/// machine that cannot spare four times that runs fewer: as many as
/// `KANI_JOBS` says.
fn kani() -> Result {
    let jobs = env::var("KANI_JOBS").unwrap_or_else(|_| "4".to_owned());
    let args = [
        "kani",
        "-p",
        "dertos-arch-cortex-m",
        "-p",
        "dertos-arch-riscv32",
        "-p",
        "dertos-model",
        "--jobs",
        &jobs,
        "--output-format",
        "terse",
    ];
    run(&root(), "cargo", &args)
}

fn qemu_all() -> Result {
    BOARDS.iter().try_for_each(run_board)
}

fn qemu(name: &str) -> Result {
    match BOARDS.iter().find(|board| board.name == name) {
        Some(board) => run_board(board),
        None => Err(format!("unknown board {name}; run `cargo xtask` for the list").into()),
    }
}

/// The name of the first stage among the programs of a board: what runs
/// at reset and starts a system only if it is signed (ADR 0029).
const FIRST: &str = "first";

/// Where the build puts the program `name` of `board` that runs with every
/// right: the first stage, or the kernel image of a scenario.
fn privileged(board: &Board, name: &str) -> Result<PathBuf> {
    if name == FIRST {
        return Ok(board.release().join(FIRST));
    }
    let images = images(board, name)?;
    Ok(images.first().ok_or("a scenario has a kernel")?.clone())
}

/// Where the build puts the programs of `scenario` for `board`: the kernel
/// image first, then the program of each task.
fn images(board: &Board, scenario: &str) -> Result<Vec<PathBuf>> {
    let release = board.release();
    let description = root().join(SYSTEMS_DIR).join(scenario);
    let description = fs::read_to_string(description.with_extension("toml"))?;
    let tasks = dertos_config::names(&description)?;
    let tasks = tasks.iter().map(|task| format!("{scenario}-{task}"));
    let programs = [scenario.to_owned()].into_iter().chain(tasks);
    Ok(programs.map(|program| release.join(program)).collect())
}

/// The scenario and its program that is loaded with the checksum of another
/// image: the scenario must end with the halt for that, before a task has
/// run, and report failure.
const SPOILED: (&str, &str) = ("image", "image-changed");

/// What is done to a system after it was signed. Whoever can write flash
/// can do either, and neither system may start (THR-06).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Tampering {
    /// Nothing.
    None,
    /// A bit of the first task's image is changed, and the checksum of the
    /// image is written anew, so that the kernel would find nothing.
    Forged,
    /// The same, and the list names the changed image. It still has the
    /// signature of the list that was signed.
    Relisted,
    /// The signed list of a system that lies in the second place is put
    /// where the first stage looks for the list of the first place.
    Misplaced,
    /// Nothing is done to the system, but the first stage finds a record
    /// of its own that the flash cannot read, because its writing was cut
    /// off. The system must start. Only the device can do it.
    Cut,
    /// Nothing is done to the system, but the first stage is protected
    /// against writing. The system must start. Only the device can do it.
    Guarded,
    /// Nothing is done to the system, but the chip starts its watchdog at
    /// reset. The system must start. Only the device can do it.
    Watched,
}

/// Runs that must end with a refusal of the first stage: the name of the
/// file with what is printed, the scenario, and what is done to it.
const REFUSED: &[(&str, &str, Tampering)] = &[
    ("forged", "schedule", Tampering::Forged),
    ("relisted", "schedule", Tampering::Relisted),
    ("misplaced", layout::UPDATE.0, Tampering::Misplaced),
];

/// A system as the emulator is given it.
pub(crate) struct Loaded {
    /// The first stage.
    pub first: PathBuf,
    /// The kernel image and then the program of each task, each with its
    /// trailer filled in.
    pub programs: Vec<PathBuf>,
    /// The file that is the list of the images followed by its signature,
    /// and where it is loaded.
    pub list: (PathBuf, u32),
    /// In the scenario of an update, the system that is installed, as
    /// files of bytes and where each is loaded: the image and the trailer
    /// of each program, and the list with its signature.
    pub received: Vec<(PathBuf, u32)>,
    /// The file that is the device's key, and where it is loaded: the
    /// page of the key, which no image covers (ADR 0047).
    pub key: (PathBuf, u32),
}

/// The tool `name` of LLVM that comes with the compiler.
fn llvm_tool(name: &str) -> Result<String> {
    let host = capture(&root(), "rustc", &["-vV"])?;
    let host = host
        .lines()
        .find_map(|line| line.strip_prefix("host: "))
        .ok_or("rustc names no host")?;
    let sysroot = capture(&root(), "rustc", &["--print", "sysroot"])?;
    Ok(format!("{}/lib/rustlib/{host}/bin/{name}", sysroot.trim()))
}

/// Makes a copy of the linked program `image` whose trailer is filled in:
/// the number of bytes that the program takes in flash, and their checksum
/// (ADR 0022). Returns where the copy is. What the build has linked stays
/// as it is, so that two builds can be compared (REQ-IMG-003).
fn stamp(board: &Board, image: &Path) -> Result<PathBuf> {
    let name = image.file_name().and_then(|name| name.to_str());
    let name = name.ok_or("a program has a name")?;
    let dir = root().join("target/images").join(board.name);
    fs::create_dir_all(&dir)?;
    let (stamped, bytes, trailer) = (
        dir.join(name),
        dir.join(format!("{name}.bytes")),
        dir.join(format!("{name}.trailer")),
    );
    let objcopy = llvm_tool("llvm-objcopy")?;
    // The bytes of the program as they will lie in flash, from the start
    // of its code region, without the trailer.
    let args = ["-O", "binary", "--remove-section=.trailer"];
    capture(
        &root(),
        &objcopy,
        &[&args[..], &[path_str(image)?, path_str(&bytes)?]].concat(),
    )?;
    let mut flash = fs::read(&bytes)?;
    if name == SPOILED.1 {
        // The checksum of an image that differs in its first bit.
        *flash.first_mut().ok_or("an image has bytes")? ^= 1;
    }
    fs::write(&trailer, dertos_config::trailer(&flash)?)?;
    let update = format!("--update-section=.trailer={}", path_str(&trailer)?);
    capture(
        &root(),
        &objcopy,
        &[&update, path_str(image)?, path_str(&stamped)?],
    )?;
    Ok(stamped)
}

/// Where `stamp` has left the bytes of the image of the stamped program
/// `program`.
pub(crate) fn bytes_of(program: &Path) -> PathBuf {
    beside(program, ".bytes")
}

/// The file whose name is that of `program` and then `suffix`.
fn beside(program: &Path, suffix: &str) -> PathBuf {
    let mut name = program.as_os_str().to_owned();
    name.push(suffix);
    PathBuf::from(name)
}

/// The code regions of `scenario` on `board`, and its version: the region
/// of the kernel, then that of each task.
fn regions(board: &Board, scenario: &str) -> (Vec<dertos_config::Memory>, u32) {
    let system = layout::system(board.laid_out(), &root().join(SYSTEMS_DIR), scenario);
    let links = [system.kernel].into_iter().chain(system.links);
    (links.map(|link| link.flash).collect(), system.version)
}

/// A copy of the linked program `image` with one bit of its code changed.
fn forge(board: &Board, image: &Path) -> Result<PathBuf> {
    let name = image.file_name().and_then(|name| name.to_str());
    let name = name.ok_or("a program has a name")?;
    let dir = root().join("target/images").join(board.name);
    fs::create_dir_all(&dir)?;
    let (forged, code) = (
        dir.join(format!("{name}-forged")),
        dir.join(format!("{name}.code")),
    );
    let objcopy = llvm_tool("llvm-objcopy")?;
    let dump = format!("--dump-section=.text={}", path_str(&code)?);
    capture(
        &root(),
        &objcopy,
        &[&dump, path_str(image)?, path_str(&forged)?],
    )?;
    let mut changed = fs::read(&code)?;
    *changed.first_mut().ok_or("a program has code")? ^= 1;
    fs::write(&code, changed)?;
    let update = format!("--update-section=.text={}", path_str(&code)?);
    capture(
        &root(),
        &objcopy,
        &[&update, path_str(image)?, path_str(&forged)?],
    )?;
    Ok(forged)
}

/// The list of the images of the stamped `programs` of `scenario`: what
/// the first stage compares the flash with (ADR 0029).
fn listed(board: &Board, scenario: &str, programs: &[PathBuf]) -> Result<Vec<u8>> {
    let (regions, version) = regions(board, scenario);
    let starts = regions.iter().map(|region| region.base);
    let images = programs.iter().map(|program| fs::read(bytes_of(program)));
    let images = images.collect::<std::io::Result<Vec<_>>>()?;
    let images: Vec<_> = starts.zip(images.iter().map(Vec::as_slice)).collect();
    Ok(dertos_config::release::list(version, &images)?)
}

/// Makes of what the build has linked for `scenario` what the emulator is
/// given: every program with its trailer, the list of their images
/// with its signature, made with the key of the emulated boards, and the
/// key that the device keeps. With
/// `tampering`, the system is then changed as an attacker would. The
/// scenario of an update is given the system that it installs as well:
/// its images where they are linked, which is the second place, and its
/// list where the task that installs it finds it. They are given as bytes
/// and not as programs, because the two kernels are linked into the same
/// RAM, which the emulator takes for a mistake.
pub(crate) fn load(board: &Board, scenario: &str, tampering: Tampering) -> Result<Loaded> {
    let linked = images(board, scenario)?;
    let stamped = linked.iter().map(|image| stamp(board, image));
    let mut programs = stamped.collect::<Result<Vec<_>>>()?;
    let mut list = listed(board, scenario, &programs)?;
    let key = root().join(BOARD_DIR).join(layout::KEY);
    let signature = dertos_config::release::sign(&key, &list)?;
    if matches!(tampering, Tampering::Forged | Tampering::Relisted) {
        let task = linked.get(1).ok_or("a system to tamper with has a task")?;
        let forged = stamp(board, &forge(board, task)?)?;
        *programs.get_mut(1).ok_or("a system has its tasks")? = forged;
    }
    if tampering == Tampering::Relisted {
        list = listed(board, scenario, &programs)?;
    }
    let dir = root().join("target/images").join(board.name);
    let mut file = dir.join(format!("{scenario}.list"));
    fs::write(&file, [list, signature].concat())?;
    let laid_out = board.laid_out();
    let mut received = Vec::new();
    if scenario == layout::UPDATE.0 {
        let next = load(board, layout::UPDATE.1, Tampering::None)?;
        for (program, region) in next.programs.iter().zip(regions(board, layout::UPDATE.1).0) {
            // The trailer is the last two words of the code region.
            let trailer = region.base.saturating_add(region.size).saturating_sub(8);
            received.push((bytes_of(program), region.base));
            received.push((beside(program, ".trailer"), trailer));
        }
        if tampering == Tampering::Misplaced {
            file = next.list.0;
        } else {
            received.push((next.list.0, laid_out.staged()));
        }
    }
    let key = dir.join("key");
    fs::write(&key, layout::TEST_KEY)?;
    Ok(Loaded {
        first: privileged(board, FIRST)?,
        programs,
        list: (file, laid_out.list(0).0),
        received,
        key: (key, laid_out.key()),
    })
}

/// Runs every scenario on `board`, and then the systems that the first
/// stage must refuse. The system that an update installs runs as part of
/// the scenario of the update.
fn run_board(board: &Board) -> Result {
    build_board(board)?;
    each(SCENARIOS, |_, scenario| {
        if *scenario == layout::UPDATE.1 {
            return Ok(());
        }
        run_scenario(board, scenario, scenario, Tampering::None)?;
        // A tampered run writes the files of its scenario anew, so it
        // comes after it and not beside it.
        let mut tampered = REFUSED.iter().filter(|(_, of, _)| of == scenario);
        tampered.try_for_each(|(name, of, tampering)| run_scenario(board, name, of, *tampering))
    })?;
    Ok(())
}

/// The emulator of `board`, told to start the first stage with `system`
/// in flash. Where what it prints goes is for the caller to say.
pub(crate) fn emulator(board: &Board, system: &Loaded) -> Result<Command> {
    // The emulator puts each program where it is linked, and the list
    // where the first stage looks for it.
    let mut loaded = Vec::new();
    for program in &system.programs {
        loaded.push("-device".to_owned());
        loaded.push(format!("loader,file={}", path_str(program)?));
    }
    let raw = [&system.list].into_iter().chain(&system.received);
    for (bytes, place) in raw.chain([&system.key]) {
        loaded.push("-device".to_owned());
        loaded.push(format!(
            "loader,file={},addr={place:#x},force-raw=on",
            path_str(bytes)?
        ));
    }
    // Counting instructions instead of real time makes the run repeatable.
    let emulation = [
        "-icount",
        "shift=0,sleep=off",
        "-display",
        "none",
        "-monitor",
        "none",
    ];
    // What a scenario prints, and what the first UART of the machine
    // sends, end up in the same file, in the order in which they happen.
    let printing = [
        "-serial",
        "stdio",
        "-semihosting-config",
        "enable=on,target=native",
    ];
    let mut emulator = Command::new(board.runner);
    emulator
        .args(board.machine)
        .args(emulation)
        .args(printing)
        .arg("-kernel")
        .arg(&system.first)
        .args(loaded)
        .stdin(Stdio::null());
    Ok(emulator)
}

/// What runs `system`, the one of `scenario`, on `board` from its first
/// stage: the emulator with the system loaded, or the debug probe once
/// the system is in the flash of the device. Where what it prints goes is
/// for the caller to say.
fn runner(board: &Board, scenario: &str, system: &Loaded, tampering: Tampering) -> Result<Command> {
    if board.name == DEVICE.name {
        device::probe(scenario, system, tampering)
    } else {
        emulator(board, system)
    }
}

/// Runs `scenario` on `board`, changed by `tampering`, and compares what
/// it prints with the file `name` of what is expected. A scenario ends
/// the emulation itself and reports success or failure through the
/// emulator's exit status; the scenario with the spoiled image and every
/// system that was tampered with must report failure.
fn run_scenario(board: &Board, name: &str, scenario: &str, tampering: Tampering) -> Result {
    // What the device alone can do to a system that is in order changes
    // nothing of what is printed.
    let expected = if matches!(
        tampering,
        Tampering::Cut | Tampering::Guarded | Tampering::Watched
    ) {
        scenario
    } else {
        name
    };
    let expected_path = root()
        .join(EXPECTED_DIR)
        .join(expected)
        .with_extension("txt");
    let on_device = board.name == DEVICE.name;
    // Some scenarios of the device alone end when its watchdog resets it.
    let bites = on_device && layout::BITTEN.contains(&scenario);
    let refused = !matches!(
        tampering,
        Tampering::None | Tampering::Cut | Tampering::Guarded | Tampering::Watched
    );
    // In one scenario of the device, two wrong bits in RAM halt it.
    let planted = on_device && scenario == layout::PLANTED;
    let must_fail = scenario == SPOILED.0 || refused || bites || planted;
    let name = format!("{} {name}", board.name);
    let system = load(board, scenario, tampering)?;
    let output = root().join(format!("target/qemu/{}.txt", name.replace(' ', "-")));
    fs::create_dir_all(output.parent().expect("output path has a parent"))?;
    let file = File::create(&output)?;
    // An emulator says what goes wrong where the scenario prints; the
    // debug probe also says there how it gets on, which is kept apart.
    let errors = if on_device {
        File::create(output.with_extension("log"))?
    } else {
        file.try_clone()?
    };
    let heard = output.with_extension("uart");
    let listener = on_device.then(|| Listener::new(&heard)).transpose()?;
    let mut emulator = runner(board, scenario, &system, tampering)?
        .stdout(file)
        .stderr(errors)
        .spawn()
        .map_err(|error| format!("cannot run {}: {error}", board.runner))?;
    // In one scenario of the device this is the master on its serial line.
    let mastered = on_device && modbus::SCENARIOS.contains(&scenario);
    let mut master = mastered
        .then(|| modbus::Master::start(scenario, &device::serial()?, &heard))
        .transpose()?;
    let mut measured = None;

    let limit = if on_device {
        device::TIMEOUT
    } else {
        QEMU_TIMEOUT
    };
    let start = Instant::now();
    let status = loop {
        if let Some(status) = emulator.try_wait()? {
            break status;
        }
        if start.elapsed() > limit {
            emulator.kill()?;
            emulator.wait()?;
            return Err(format!("{name}: no result after {limit:?}").into());
        }
        // A master that has found something wrong ends the run.
        if master.as_ref().is_some_and(modbus::Master::ended)
            && let Some(ended) = master.take()
        {
            match ended.finish() {
                Ok(said) => measured = Some(said),
                Err(wrong) => {
                    emulator.kill()?;
                    emulator.wait()?;
                    return Err(format!("{name}: {wrong}").into());
                }
            }
        }
        thread::sleep(Duration::from_millis(20));
    };
    if let Some(ended) = master.take() {
        measured = Some(ended.finish().map_err(|wrong| format!("{name}: {wrong}"))?);
    }

    let mut printed = fs::read_to_string(&output)?;
    if on_device {
        printed.truncate(printed.find(PROBE_ENDS).unwrap_or(printed.len()));
    }
    // What the UART of the device sent comes another way than what was
    // printed; an emulator has put both into one file.
    let mut sent = listener.map_or(Ok(Vec::new()), Listener::heard)?;
    // What the slave sent was for the master. When the master sent depends
    // on the computer, so only the order of the kernel entries is compared.
    if mastered {
        sent.clear();
        printed = untimed(&printed);
    }
    // In the reference application the order itself depends on that.
    if scenario == SUMMARIZED {
        printed = summary(&printed);
    }
    let expected = fs::read(expected_path)?;
    if !device::merged(&expected, printed.as_bytes(), &sent) {
        let sent = String::from_utf8_lossy(&sent);
        // What the debug probe said is all there is if nothing was printed.
        let said = if on_device {
            fs::read_to_string(output.with_extension("log"))?
        } else {
            String::new()
        };
        return Err(format!("{name}: unexpected output:\n{printed}{sent}{said}").into());
    }
    if status.success() == must_fail {
        return Err(format!("{name}: the scenario reported the wrong outcome ({status})").into());
    }
    if on_device && device::bitten()? != bites {
        let said = if bites { "did not reset" } else { "reset" };
        return Err(format!("{name}: the watchdog {said} the device").into());
    }
    // A reset forgets that the chip was in Stop, so only a run that ends
    // without one says.
    let deepest = format!("- {}", board.laid_out().machine.sleeps.len());
    let deep = String::from_utf8_lossy(&expected)
        .lines()
        .any(|line| line == deepest || line.ends_with(&format!(" {deepest}")));
    if on_device && !bites && device::stopped()? != deep {
        let said = if deep { "never went" } else { "went" };
        return Err(format!("{name}: the device {said} into Stop").into());
    }
    match measured {
        Some(said) => println!("{name}: as expected; measured {said}"),
        None => println!("{name}: as expected"),
    }
    Ok(())
}

/// The scenario whose output is compared as a summary: the reference
/// application (ADR 0049).
const SUMMARIZED: &str = "node";

/// What `printed`, without times, says in the end: each line once, in
/// order, and of the last the end without how many kernel entries it took.
/// So which tasks ran, how deep the machine slept, and how it ended.
fn summary(printed: &str) -> String {
    let lines: BTreeSet<&str> = printed
        .lines()
        .map(|line| line.split_once(" after ").map_or(line, |(end, _)| end))
        .collect();
    lines.into_iter().map(|line| format!("{line}\n")).collect()
}

/// `printed` without the time at which each kernel entry was made: each
/// line without its first word, where that is a number.
fn untimed(printed: &str) -> String {
    let lines = printed.lines().map(|line| match line.split_once(' ') {
        Some((time, rest)) if time.parse::<u64>().is_ok() => rest,
        _ => line,
    });
    lines.map(|line| format!("{line}\n")).collect()
}

/// Writes a new private key to `file`, which must not exist: a key that
/// signs systems, for a tree of type `tree` (5 if left out, for 32
/// signatures; 9 for 33 million). What nobody can guess of it comes from
/// the operating system, and only the owner of the file may read it.
fn key(file: &Path, tree: Option<&str>) -> Result {
    let tree = tree.map_or(Ok(5), str::parse)?;
    let mut secret = [0; 48];
    File::open("/dev/urandom")?.read_exact(&mut secret)?;
    let text = dertos_config::release::key(&secret, tree)?;
    // Readable by its owner only, from the first byte.
    let mut created = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(file)?;
    created.write_all(text.as_bytes())?;
    println!(
        "{}: a new private key. Keep it secret, and keep no older copy of it.",
        file.display()
    );
    Ok(())
}

/// Translates the verified crate to Lean: Charon turns Rust into LLBC, then
/// Aeneas turns LLBC into pure Lean functions in `dest`.
fn extract(dest: &Path) -> Result {
    let tools = tools_dir();
    let llbc = root().join("target/extract/dertos_core.llbc");
    fs::create_dir_all(llbc.parent().expect("llbc path has a parent"))?;
    fs::create_dir_all(dest)?;

    let charon = tools.join("aeneas/charon/bin/charon");
    let dest_file = format!("--dest-file={}", llbc.display());
    let args = ["cargo", "--preset=aeneas", &dest_file];
    run(&root().join(VERIFIED_CRATE), path_str(&charon)?, &args)?;

    let aeneas = tools.join("aeneas/bin/aeneas");
    let args = [
        "-backend",
        "lean",
        path_str(&llbc)?,
        "-dest",
        path_str(dest)?,
    ];
    run(&root(), path_str(&aeneas)?, &args)
}

fn extract_check() -> Result {
    let fresh = root().join("target/extract/lean");
    if fresh.exists() {
        fs::remove_dir_all(&fresh)?;
    }
    extract(&fresh)?;
    let checked_in = root().join(EXTRACTED_DIR);
    let args = ["-r", path_str(&checked_in)?, path_str(&fresh)?];
    run(&root(), "diff", &args)
        .map_err(|_| "extracted Lean code is out of date; run `cargo xtask extract`".into())
}

/// Builds the proofs. `DeRTOS/Audit.lean` is part of the build and fails it
/// if any theorem depends on `sorry` or on an axiom outside the allowlist.
fn lean() -> Result {
    let proofs = root().join("proofs");
    // A proof module the audit does not import is neither built nor audited,
    // yet its `PROVES:` tags would still count as evidence.
    let audit = fs::read_to_string(proofs.join("DeRTOS/Audit.lean"))?;
    for entry in fs::read_dir(proofs.join("DeRTOS/Proofs"))? {
        let path = entry?.path();
        let module = path
            .file_stem()
            .and_then(|stem| stem.to_str())
            .unwrap_or_default();
        if !audit.contains(&format!("import DeRTOS.Proofs.{module}\n")) {
            return Err(format!("DeRTOS/Audit.lean does not import {}", path.display()).into());
        }
    }
    run(&proofs, "lake", &["build"])
}

/// What says how many things the slow checks do at once.
const JOBS: &str = "DERTOS_JOBS";

/// How many things the slow checks do at once: as many as `JOBS` says, or
/// one. More than one is for a machine with processors and memory to spare.
fn jobs() -> usize {
    let jobs = env::var(JOBS).ok().and_then(|jobs| jobs.parse().ok());
    jobs.filter(|jobs| *jobs > 0).unwrap_or(1)
}

/// Does `work` on each of `items`, on as many of them at once as `jobs`
/// says, and returns what it gave for each, in their order, or a failure.
/// `work` is told which of the workers it is, counted from zero: no two
/// that run at the same time are the same.
fn each<T: Sync, R: Send>(
    items: &[T],
    work: impl Fn(usize, &T) -> Result<R> + Sync,
) -> Result<Vec<R>> {
    let next = AtomicUsize::new(0);
    let worker = |worker: usize| {
        let mut done = Vec::new();
        loop {
            let index = next.fetch_add(1, Ordering::Relaxed);
            let Some(item) = items.get(index) else {
                return Ok(done);
            };
            // An error need not be something that a thread can hand on.
            let result = work(worker, item).map_err(|error| error.to_string())?;
            done.push((index, result));
        }
    };
    let worker = &worker;
    let results: Vec<std::result::Result<Vec<_>, String>> = thread::scope(|scope| {
        let workers = 0..jobs().min(items.len());
        let workers: Vec<_> = workers.map(|w| scope.spawn(move || worker(w))).collect();
        let results = workers.into_iter().map(|worker| worker.join());
        results
            .map(|result| result.expect("a worker does not panic"))
            .collect()
    });
    let mut all = Vec::new();
    for result in results {
        all.extend(result?);
    }
    all.sort_by_key(|(index, _)| *index);
    Ok(all.into_iter().map(|(_, result)| result).collect())
}

/// What keeps git, which the Lean build calls in the packages that it uses,
/// from taking the repository of this project for one of them. A package
/// whose own repository is damaged would otherwise have its remote set and
/// its files checked out here (it happened: a system clears old folders
/// from a temporary directory). Git does not look above this directory.
fn git_limit() -> (&'static str, PathBuf) {
    let packages = root().join("proofs/.lake/packages");
    ("GIT_CEILING_DIRECTORIES", packages)
}

fn run(dir: &Path, program: &str, args: &[&str]) -> Result {
    run_with(dir, program, args, &[])
}

/// Runs a program with additional environment variables.
fn run_with(dir: &Path, program: &str, args: &[&str], env: &[(&str, &str)]) -> Result {
    println!("$ {program} {}", args.join(" "));
    let status = Command::new(program)
        .args(args)
        .envs([git_limit()])
        .envs(env.iter().copied())
        .current_dir(dir)
        .status()
        .map_err(|error| format!("cannot run {program}: {error}"))?;
    if status.success() {
        Ok(())
    } else {
        Err(format!("{program} failed ({status})").into())
    }
}

/// Runs a program and returns what it prints.
fn capture(dir: &Path, program: &str, args: &[&str]) -> Result<String> {
    let output = Command::new(program)
        .args(args)
        .current_dir(dir)
        .output()
        .map_err(|error| format!("cannot run {program}: {error}"))?;
    if output.status.success() {
        Ok(String::from_utf8_lossy(&output.stdout).into_owned())
    } else {
        Err(format!("{program} {} failed ({})", args.join(" "), output.status).into())
    }
}

/// The repository root.
fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("xtask lives one level below the repository root")
        .to_path_buf()
}

/// Where Charon and Aeneas are installed (see `docs/verification/tools.md`).
fn tools_dir() -> PathBuf {
    match env::var_os("DERTOS_TOOLS") {
        Some(dir) => PathBuf::from(dir),
        None => env::home_dir()
            .expect("home directory is known")
            .join(".local/share/dertos-tools"),
    }
}

/// Adds to `found` the files of `dir`, and of the directories in it, whose
/// names end in one of `ends`.
fn files(dir: &Path, ends: &[&str], found: &mut Vec<PathBuf>) -> Result {
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            files(&path, ends, found)?;
        } else if ends
            .iter()
            .any(|end| path_str(&path).is_ok_and(|p| p.ends_with(end)))
        {
            found.push(path);
        }
    }
    Ok(())
}

fn path_str(path: &Path) -> Result<&str> {
    path.to_str()
        .ok_or_else(|| format!("path is not valid UTF-8: {}", path.display()).into())
}

#[cfg(test)]
mod tests {
    use super::summary;

    // TESTS: REQ-APP-001
    #[test]
    fn a_summary_says_what_ran_and_how_it_ended() {
        let printed = "0\n- 2\n3\n0\n- 1\n- 2\nsafe state after 812 kernel entries\n";
        assert_eq!(summary(printed), "- 1\n- 2\n0\n3\nsafe state\n");
    }
}
