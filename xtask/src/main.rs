//! Project automation for DeRTOS.
//!
//! Run `cargo xtask` for the list of commands. `cargo xtask ci` runs every
//! check; hosted CI, if any, only calls that.

#![allow(
    clippy::expect_used,
    reason = "a tool for the development machine; a failure stops it with a message"
)]

mod assurance;
mod deep;
mod documents;
mod inject;
mod stack;
mod tasks;
mod trace;

use std::error::Error;
use std::fs::File;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};
use std::{env, fs, thread};

type Result<T = ()> = std::result::Result<T, Box<dyn Error>>;

/// A check: its command name, a one-line description, and what it runs.
type Check = (&'static str, &'static str, fn() -> Result);

/// Every check, in the order `ci` runs them: cheapest first.
const CHECKS: &[Check] = &[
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
    ("build", "build the kernel for every board", build),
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
    (
        "tasks",
        "check that the tasks contain no unsafe code",
        tasks::check,
    ),
    ("miri", "run host unit tests under Miri", miri),
    ("kani", "model-check the architecture shell", kani),
    (
        "extract-check",
        "check that the extracted Lean code is current",
        extract_check,
    ),
    (
        "core-surface",
        "check what the core depends on",
        assurance::core_surface,
    ),
    ("lean", "check all Lean proofs and audit their axioms", lean),
    ("qemu", "run every scenario on every board", qemu_all),
    ("trace", "check requirements traceability", trace::check),
    (
        "seeds",
        "check that every seeded fault of `deep` still applies to the code",
        deep::apply,
    ),
    (
        "documents",
        "check that every document has a TL;DR and an ELI5",
        documents::check,
    ),
];

/// A QEMU machine that the scenarios run on.
struct Board {
    name: &'static str,
    target: &'static str,
    emulator: &'static str,
    machine: &'static [&'static str],
}

const BOARDS: &[Board] = &[
    Board {
        name: "mps2-an505",
        target: "thumbv8m.main-none-eabi",
        emulator: "qemu-system-arm",
        machine: &["-machine", "mps2-an505", "-cpu", "cortex-m33"],
    },
    Board {
        name: "mps2-an386",
        target: "thumbv7em-none-eabi",
        emulator: "qemu-system-arm",
        machine: &["-machine", "mps2-an386", "-cpu", "cortex-m4"],
    },
    Board {
        name: "riscv32-virt",
        target: "riscv32imac-unknown-none-elf",
        emulator: "qemu-system-riscv32",
        machine: &["-machine", "virt", "-bios", "none"],
    },
];

/// The crates that run on the boards. Each scenario is a kernel image, a
/// binary of the first, and a program `<scenario>-<task>` for each task of
/// its system in `SYSTEMS_DIR`, a binary of the second. Together they must
/// print the file of the scenario's name in `EXPECTED_DIR` on every board.
const BOARD_CRATE: &str = "dertos-board-qemu";
const TASKS_CRATE: &str = "dertos-qemu-tasks";
const DEVICE_CRATES: &[&str] = &["-p", BOARD_CRATE, "-p", TASKS_CRATE];
const SYSTEMS_DIR: &str = "boards/qemu/systems";
const SCENARIOS: &[&str] = &[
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

/// The crate that generates the static tables of a system. It runs on the
/// development machine and has no unsafe code, so Miri has nothing to find.
const GENERATOR: &[&str] = &["-p", "dertos-config"];

/// Other crates with host tests that Miri does not run: the reference model
/// has no unsafe code, and its hundreds of thousands of cases would take an
/// interpreter hours.
const HOST_ONLY_TESTED: &[&str] = &["-p", "dertos-model", "-p", "xtask"];

/// The crate Aeneas translates to Lean, and where the result goes.
const VERIFIED_CRATE: &str = "crates/dertos-core";
const EXTRACTED_DIR: &str = "proofs/DeRTOS/Extracted";

fn main() {
    let mut args = env::args().skip(1);
    let command = args.next().unwrap_or_default();
    let result = match (command.as_str(), args.next()) {
        ("ci", _) => ci(),
        ("deep", _) => deep::check(),
        ("extract", _) => extract(&root().join(EXTRACTED_DIR)),
        ("qemu", Some(board)) if board != "--all" => qemu(&board),
        ("inject", board) => inject::check(board.as_deref()),
        ("stack", Some(board)) => stack::check(Some(&board)),
        ("trace", Some(accept)) if accept == "accept" => trace::accept(),
        (name, _) => match CHECKS.iter().find(|(check, ..)| *check == name) {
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
    for (name, about, _) in CHECKS {
        println!("  {name:<14} {about}");
    }
    println!("  {:<14} run every scenario on one board", "qemu <board>");
    println!(
        "  {:<14} seed faults and check that each is caught (slow)",
        "deep"
    );
    println!(
        "  {:<14} change bits in running systems and report what becomes of them",
        "inject [board]"
    );
    println!(
        "  {:<14} record the traceability state as reviewed",
        "trace accept"
    );
    println!("  {:<14} regenerate the extracted Lean code", "extract");
    let boards: Vec<_> = BOARDS.iter().map(|board| board.name).collect();
    println!("\nboards: {}", boards.join(", "));
}

fn ci() -> Result {
    let mut seconds = Vec::new();
    for (name, _, run) in CHECKS {
        println!("\n== {name} ==");
        let start = Instant::now();
        run()?;
        seconds.push(format!("{name} {}", start.elapsed().as_secs()));
    }
    println!("\nAll checks passed. Seconds: {}.", seconds.join(", "));
    Ok(())
}

fn fmt() -> Result {
    run(&root(), "cargo", &["fmt", "--all", "--check"])
}

/// Lints the host crates, then the code that only exists on each board.
fn lint() -> Result {
    let deny = ["--", "-D", "warnings"];
    let host = [&["clippy", "--all-targets"], &deny[..]].concat();
    run(&root(), "cargo", &host)?;
    for board in BOARDS {
        let args = [
            &["clippy"],
            DEVICE_CRATES,
            &["--target", board.target],
            &deny[..],
        ]
        .concat();
        run(&root(), "cargo", &args)?;
    }
    Ok(())
}

fn build() -> Result {
    BOARDS.iter().try_for_each(build_board)
}

fn build_board(board: &Board) -> Result {
    let args = [
        &["build", "--release"],
        DEVICE_CRATES,
        &["--target", board.target],
    ]
    .concat();
    run(&root(), "cargo", &args)
}

fn test() -> Result {
    run(
        &root(),
        "cargo",
        &[&["test"], MIRI_TESTED, GENERATOR, HOST_ONLY_TESTED].concat(),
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

/// Where the build puts the programs of `scenario` for `board`: the kernel
/// image first, then the program of each task.
fn images(board: &Board, scenario: &str) -> Result<Vec<PathBuf>> {
    let release = root().join("target").join(board.target).join("release");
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

/// Runs every scenario on `board`.
fn run_board(board: &Board) -> Result {
    build_board(board)?;
    SCENARIOS
        .iter()
        .try_for_each(|scenario| run_scenario(board, scenario))
}

/// The emulator of `board`, told to run the kernel image that is the first
/// of `programs` with the tasks that are the others. Where what it prints
/// goes is for the caller to say.
fn emulator(board: &Board, programs: &[PathBuf]) -> Result<Command> {
    let (kernel, tasks) = programs.split_first().ok_or("a scenario has a kernel")?;
    // The emulator puts each task where it is linked, next to the kernel.
    let mut loaded = Vec::new();
    for task in tasks {
        loaded.push("-device".to_owned());
        loaded.push(format!("loader,file={}", path_str(task)?));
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
    let mut emulator = Command::new(board.emulator);
    emulator
        .args(board.machine)
        .args(emulation)
        .args(printing)
        .arg("-kernel")
        .arg(kernel)
        .args(loaded)
        .stdin(Stdio::null());
    Ok(emulator)
}

/// Runs `scenario` on `board` and compares what it prints with what is
/// expected. A scenario ends the emulation itself and reports success or
/// failure through the emulator's exit status; the scenario with the
/// spoiled image must report failure.
fn run_scenario(board: &Board, scenario: &str) -> Result {
    let name = format!("{} {scenario}", board.name);
    let images = images(board, scenario)?;
    let images = images.iter().map(|image| stamp(board, image));
    let images = images.collect::<Result<Vec<_>>>()?;
    let output = root().join(format!("target/qemu/{}-{scenario}.txt", board.name));
    fs::create_dir_all(output.parent().expect("output path has a parent"))?;
    let file = File::create(&output)?;
    let mut emulator = emulator(board, &images)?
        .stdout(file.try_clone()?)
        .stderr(file)
        .spawn()
        .map_err(|error| format!("cannot run {}: {error}", board.emulator))?;

    let start = Instant::now();
    let status = loop {
        if let Some(status) = emulator.try_wait()? {
            break status;
        }
        if start.elapsed() > QEMU_TIMEOUT {
            emulator.kill()?;
            emulator.wait()?;
            return Err(format!("{name}: no result after {QEMU_TIMEOUT:?}").into());
        }
        thread::sleep(Duration::from_millis(20));
    };

    let printed = fs::read_to_string(&output)?;
    let expected_path = root()
        .join(EXPECTED_DIR)
        .join(scenario)
        .with_extension("txt");
    if printed != fs::read_to_string(expected_path)? {
        return Err(format!("{name}: unexpected output:\n{printed}").into());
    }
    if status.success() == (scenario == SPOILED.0) {
        return Err(format!("{name}: the scenario reported the wrong outcome ({status})").into());
    }
    println!("{name}: as expected");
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

fn run(dir: &Path, program: &str, args: &[&str]) -> Result {
    run_with(dir, program, args, &[])
}

/// Runs a program with additional environment variables.
fn run_with(dir: &Path, program: &str, args: &[&str], env: &[(&str, &str)]) -> Result {
    println!("$ {program} {}", args.join(" "));
    let status = Command::new(program)
        .args(args)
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

fn path_str(path: &Path) -> Result<&str> {
    path.to_str()
        .ok_or_else(|| format!("path is not valid UTF-8: {}", path.display()).into())
}
