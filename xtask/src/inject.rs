//! Faults injected into a system while the emulator runs it (ADR 0023).
//!
//! One bit is changed through the debug port of the emulator: in the image
//! of the kernel or of a task, in the list of the images or its signature,
//! or in the first stage, before the machine starts; or in the memory of
//! the kernel while the processor waits for the next trap. What the
//! scenario prints after that says whether the first stage or the kernel
//! noticed.
//!
//! The memory of the kernel is changed only while no task runs. The
//! emulator's clock counts instructions, and when the machine is stopped
//! it moves that clock on to the next alarm: a stop while a task runs
//! would change what the scenario does. While the processor waits, the
//! clock goes to the next alarm in any case, and a stop changes nothing.
//!
//! The registers of the memory protection unit are changed in the same way,
//! while the processor waits (ADR 0043), and so are, on the Arm boards,
//! other settings of the processor (ADR 0044).
//!
//! On the Arm boards the interrupt with which hardware reports its own
//! failure is made to come as well (ADR 0038). The system has to halt
//! there, so a changed clock does not matter.

use std::fs::{self, File};
use std::io::{Read, Write};
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};
use std::{fmt, thread};

use crate::{
    BOARDS, Board, EXPECTED_DIR, Loaded, Result, Tampering, build_board, bytes_of, capture, each,
    emulator, llvm_tool, load, path_str, root, stamp,
};

/// The scenarios that faults are injected into: one with messages, one
/// with a time budget, a supervisor and a restart, and one in which the
/// kernel checks itself again at an interval.
const SCENARIOS: &[&str] = &["ipc", "budget", "check"];

/// The scenario whose kernel checks the images again while the system
/// runs, and its task that stops at once: a bit that changes in the image
/// of that task changes nothing that the task does, and still the system
/// must halt for it (REQ-CHK-001).
const CHECKED: (&str, &str) = ("check", "check-bystander");

/// How many bits are changed in each kind of memory, for each scenario on
/// each board.
const FLIPS: usize = 25;

/// How long a scenario with a changed bit may run before it counts as hung.
/// One that ends takes a fraction of a second on a machine that does
/// nothing else, and has taken more than five seconds beside the other
/// slow checks: a limit that short made runs that end count as hung.
const PATIENCE: Duration = Duration::from_secs(20);

/// How the lines begin with which a board halts because something is
/// wrong. After the first is why the first stage starts neither the
/// system in the first place nor one in the second.
const HALTS: &[&str] = &[
    "first stage fault",
    "no system: ",
    "bad image",
    "bad configuration",
    "kernel state corrupt",
    "kernel fault",
    FAILED,
];

/// What a board prints when its hardware reports a failure (ADR 0038).
const FAILED: &str = "hardware failure";

/// The register through which software makes the interrupt of a Cortex-M
/// processor come that nothing holds back, and what is written there, as
/// the bytes of a word. An emulator has no hardware that fails. The debug
/// port has the rights of what runs, and a task has none to this register.
const INTERRUPT: &str = "Me000ed04,4:00000080";

/// The registers of the protection unit of a Cortex-M processor: what turns
/// it on, which region is selected, and the two of the selected region.
const MPU_CTRL: u32 = 0xE000_ED94;
const MPU_RNR: u32 = 0xE000_ED98;
const MPU_REGION: [u32; 2] = [0xE000_ED9C, 0xE000_EDA0];

/// How many regions the unit has on the emulated machines, and how many of
/// them the kernel gives to tasks: the first ones.
const REGIONS: u32 = 8;
const USED: u32 = 4;

/// Other settings of a Cortex-M processor that never change while a system
/// runs, each with a bit of it and what the change does.
const PROCESSOR: &[(&str, u32, u32)] = &[
    ("a division by zero is a fault or none", 0xE000_ED14, 4),
    (
        "a fault of a task has a handler of its own",
        0xE000_ED24,
        16,
    ),
    (
        "system calls have another priority than the rest",
        0xE000_ED1C,
        31,
    ),
    ("the timer has another priority", 0xE000_ED20, 31),
    ("the first line has another priority", 0xE000_E400, 7),
    ("the sixth line has another priority", 0xE000_E404, 15),
];

/// The number that the debug port gives to the first of the control
/// registers of a RISC-V processor, and the numbers of those of its
/// protection unit among them.
const CSRS: u32 = 66;
const PMPCFG0: u32 = 0x3A0;
const PMPADDR0: u32 = 0x3B0;

/// What the first stage prints when an image of the system is not the one
/// listed, and when the list is not signed. The scenarios have no system
/// in the second place, which is no signed list either. A change in the
/// trailer of an image, which no list covers, is for the kernel to find,
/// and it prints the third.
const BAD_IMAGE: &str = "no system: bad image, bad signature\n";
const BAD_SIGNATURE: &str = "no system: bad signature, bad signature\n";
const BAD_TRAILER: &str = "bad image\n";

/// Whether a change in an image was refused before a task ran.
fn refused(verdict: Verdict, printed: &str) -> bool {
    verdict == Verdict::Halted && [BAD_IMAGE, BAD_TRAILER].contains(&printed)
}

/// Changes bits in every scenario of `SCENARIOS` on every board, or on the
/// board of the given name, and reports what became of each. Fails if a
/// changed bit in the image of a task did not keep the system from
/// starting, or if one in the memory of the kernel changed what the system
/// did without halting it.
pub fn check(board: Option<&str>) -> Result {
    let boards = BOARDS
        .iter()
        .filter(|b| board.is_none_or(|name| b.name == name));
    let mut campaigns = Vec::new();
    for board in boards {
        build_board(board)?;
        campaigns.extend(SCENARIOS.iter().map(|scenario| (board, *scenario)));
    }
    if campaigns.is_empty() {
        return Err("no such board".into());
    }
    let failures = each(&campaigns, |worker, (board, scenario)| {
        campaign(board, scenario, worker)
    })?;
    let failures = failures.concat();
    if failures.is_empty() {
        Ok(())
    } else {
        Err(format!("a changed bit went unnoticed:\n{}", failures.join("\n")).into())
    }
}

/// What became of a changed bit.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Verdict {
    /// The system printed what it prints without the change up to some
    /// line, and then halted because something was wrong.
    Halted,
    /// The system printed what it prints without the change.
    Harmless,
    /// The system printed something else, and did not halt for it at once.
    Unnoticed,
    /// The system did not end.
    Hung,
}

/// One changed bit: where, and in which of the waits of the processor,
/// counted from 1. Wait 0 is before the machine starts.
#[derive(Clone, Copy)]
struct Flip {
    wait: usize,
    address: u32,
    bit: u32,
}

impl fmt::Display for Flip {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let Self { wait, address, bit } = self;
        write!(f, "wait {wait}, address {address:#x}, bit {bit}")
    }
}

/// A register with settings, by what reads and what writes it
/// through the debug port, and the region to select before, if it is one of
/// those that every region has.
struct Setting {
    region: Option<u32>,
    read: String,
    write: String,
}

impl Setting {
    /// A register of a Cortex-M processor.
    fn word(region: Option<u32>, address: u32) -> Self {
        Self {
            region,
            read: format!("m{address:x},4"),
            write: format!("M{address:x},4:"),
        }
    }

    /// A control register of a RISC-V processor.
    fn csr(number: u32) -> Self {
        let number = CSRS.saturating_add(number);
        Self {
            region: None,
            read: format!("p{number:x}"),
            write: format!("P{number:x}="),
        }
    }
}

/// The bits of settings that are changed, each with what its change does: of
/// the protection unit the whole unit, each region that tasks use, and each
/// that none uses and that was turned off at reset; and of a Cortex-M
/// processor those of [`PROCESSOR`].
fn settings(target: &str) -> Vec<(String, Setting, u32)> {
    let mut settings = Vec::new();
    if target.starts_with("thumb") {
        let [base, limits] = MPU_REGION;
        settings.push(("the unit is off".into(), Setting::word(None, MPU_CTRL), 0));
        for region in 0..REGIONS {
            let setting = Setting::word(Some(region), limits);
            settings.push((format!("region {region} is on or off"), setting, 0));
        }
        for region in 0..USED {
            let setting = Setting::word(Some(region), base);
            settings.push((format!("region {region} is elsewhere"), setting, 12));
        }
        for (what, address, bit) in PROCESSOR {
            settings.push(((*what).into(), Setting::word(None, *address), *bit));
        }
    } else {
        for entry in 0..USED {
            let what = format!("entry {entry} permits something else");
            let bit = entry.saturating_mul(8);
            settings.push((what, Setting::csr(PMPCFG0), bit));
            let setting = Setting::csr(PMPADDR0.saturating_add(entry));
            settings.push((format!("entry {entry} is elsewhere"), setting, 10));
        }
        for others in 1..4_u32 {
            let what = format!("entry {} is on", others.saturating_mul(USED));
            let setting = Setting::csr(PMPCFG0.saturating_add(others));
            settings.push((what, setting, 3));
        }
    }
    settings
}

/// What is done to a running system.
#[derive(Clone, Copy)]
enum Fault<'a> {
    /// A bit is changed.
    Bit(Flip),
    /// A bit of a setting is changed, at a wait.
    Setting(&'a Setting, u32, usize),
    /// The hardware reports a failure when the processor first comes to
    /// this address.
    Failure(u32),
}

/// What a scenario did: what it printed, whether it reported success (or
/// nothing, because it did not end), and, while the waits were counted, how
/// often the processor waited and the most stack that the kernel had used
/// at one of them.
struct Run {
    printed: String,
    success: Option<bool>,
    waits: usize,
    stack: u32,
}

/// A range of addresses to change bits in.
#[derive(Clone, Copy)]
struct Span {
    base: u32,
    bytes: u32,
}

/// What may become of a changed bit, given also what the scenario printed.
type Allowed = fn(Verdict, &str) -> bool;

// TESTS: REQ-FLT-003
// TESTS: REQ-MPU-006
// TESTS: REQ-SET-001
/// Makes the hardware report a failure, and changes bits in the registers of
/// the protection unit and other settings, in the memory of the kernel, in its image, in the images of the tasks, in the list of the
/// images with its signature and in the first stage of `scenario` on
/// `board`. Prints what became of them, and returns what had an outcome
/// that is not allowed: for a failure of the hardware, anything but the
/// halt for it (ADR 0038); in a setting, anything but a halt (ADR 0043,
/// ADR 0044); in the memory of the kernel, anything but a halt
/// or no difference (ADR 0024); in the image of the kernel or of a task,
/// anything but the refusal of a bad image before anything else is printed,
/// by the first stage or, for the trailer of a region, by the kernel (ADR
/// 0022, ADR 0029); in the list or its signature, anything but the refusal
/// of a bad signature. A change in the first stage may end in anything:
/// nothing checks what checks everything else. Where the kernel checks the images again while the system runs, a
/// bit in the image of a task that has stopped is changed later as well,
/// and anything but the halt for a bad image is not allowed (ADR 0026).
fn campaign(board: &Board, scenario: &str, worker: usize) -> Result<Vec<String>> {
    let loaded = load(board, scenario, Tampering::None)?;
    let programs = loaded.programs.split_first();
    let (kernel, tasks) = programs.ok_or("a scenario has a kernel")?;
    let expected = root().join(EXPECTED_DIR).join(scenario);
    let expected = fs::read_to_string(expected.with_extension("txt"))?;

    let symbols = capture(
        &root(),
        &llvm_tool("llvm-nm")?,
        &["--demangle", "--print-size", path_str(kernel)?],
    )?;
    let idle = symbol(&symbols, "dertos_idle")?.base;
    let memory = symbol(&symbols, &format!("{scenario}::SYSTEM"))?;
    // The kernel's stack is watched over twice the bytes that it needs at
    // most (ADR 0025), from its top downwards.
    let needed = u32::try_from(crate::stack::needed(board, path_str(kernel)?)?)?;
    let watched = needed.saturating_mul(2);
    let top = symbol(&symbols, "__stack_top")?.base;
    let system = System {
        board,
        dir: root().join("target/inject").join(worker.to_string()),
        loaded: &loaded,
        idle,
        stack: Span {
            base: top.saturating_sub(watched),
            bytes: watched,
        },
    };

    // Without a change, the scenario prints what is expected, although the
    // machine is stopped at every wait; this also counts the waits.
    let clean = system.run(None, true)?;
    if clean.printed != expected || clean.success != Some(true) {
        return Err(format!("{} {scenario}: not as expected without a fault", board.name).into());
    }

    let name = format!("{} {scenario}", board.name);
    println!(
        "{name}: the kernel used {} bytes of stack, of {needed} that it needs at most",
        clean.stack
    );
    if clean.stack > needed {
        return Err(format!("{name}: more stack used than the bound allows").into());
    }
    let mut dice = Dice::new(&name);
    let mut failures = Vec::new();
    // What the hardware may interrupt: the start of the kernel, an entry
    // of it, and the wait. The kernel halts at once (REQ-FLT-003). While a
    // task runs the debug port cannot make the interrupt come. The emulated
    // RISC-V machine has no such interrupt.
    if board.target.starts_with("thumb") {
        for (when, place) in [
            (
                "while the kernel starts",
                symbol(&symbols, "dertos_init")?.base,
            ),
            ("in the kernel", symbol(&symbols, "dertos_trap")?.base),
            ("while the processor waits", idle),
        ] {
            let run = system.run(Some(Fault::Failure(place)), false)?;
            let halted = verdict(&expected, &run) == Verdict::Halted
                && run.printed.lines().last() == Some(FAILED);
            println!(
                "{name}: the hardware fails {when}: {}",
                if halted { "halted" } else { "NOT halted" }
            );
            if !halted {
                let printed = difference(&expected, &run.printed);
                failures.push(format!("{name}: the hardware fails {when}: {printed}"));
            }
        }
    }
    let settings = settings(board.target);
    let mut dice_of_settings = Dice::new(&format!("{name} settings"));
    let mut halted = 0_usize;
    for (what, setting, bit) in &settings {
        let wait = dice_of_settings.wait(clean.waits);
        let run = system.run(Some(Fault::Setting(setting, *bit, wait)), false)?;
        if verdict(&expected, &run) == Verdict::Halted {
            halted = halted.saturating_add(1);
        } else {
            let printed = difference(&expected, &run.printed);
            failures.push(format!("{name}: settings: wait {wait}, {what}: {printed}"));
        }
    }
    println!("{name}: settings, {} bits: {halted} halted", settings.len());
    let mut report = |what: &str, spans: &[Span], waits: usize, allowed: Allowed| -> Result {
        let mut counts = [0_usize; 4];
        let mut unnoticed = Vec::new();
        for _ in 0..FLIPS {
            let flip = dice.flip(spans, waits);
            let run = system.run(Some(Fault::Bit(flip)), false)?;
            let verdict = verdict(&expected, &run);
            if let Some(count) = counts.get_mut(verdict as usize) {
                *count = count.saturating_add(1);
            }
            if matches!(verdict, Verdict::Unnoticed | Verdict::Hung) {
                unnoticed.push(format!(
                    "    {flip}: {}",
                    difference(&expected, &run.printed)
                ));
            }
            if !allowed(verdict, &run.printed) {
                failures.push(format!("{name}: {what}: {flip}"));
            }
        }
        let [halted, harmless, wrong, hung] = counts;
        println!(
            "{name}: {what}, {FLIPS} bits: {halted} halted, {harmless} harmless, \
             {wrong} unnoticed, {hung} hung"
        );
        if !unnoticed.is_empty() {
            println!("{}", unnoticed.join("\n"));
        }
        Ok(())
    };

    report(
        "memory of the kernel",
        &[memory],
        clean.waits,
        |verdict, _| matches!(verdict, Verdict::Halted | Verdict::Harmless),
    )?;
    report("image of the kernel", &flash(kernel)?, 0, refused)?;
    let mut of_tasks = Vec::new();
    for task in tasks {
        of_tasks.extend(flash(task)?);
    }
    report("images of the tasks", &of_tasks, 0, refused)?;
    let (list, place) = &loaded.list;
    let signed = Span {
        base: *place,
        bytes: u32::try_from(fs::metadata(list)?.len())?,
    };
    report(
        "list of the images and its signature",
        &[signed],
        0,
        |verdict, printed| verdict == Verdict::Halted && printed == BAD_SIGNATURE,
    )?;
    // Stamped only to learn which bytes are its image.
    let first = stamp(board, &loaded.first)?;
    report("image of the first stage", &flash(&first)?, 0, |_, _| true)?;
    if scenario == CHECKED.0 {
        let stopped = tasks.iter().find(|task| task.ends_with(CHECKED.1));
        let stopped = flash(stopped.ok_or("the scenario has a task that stops")?)?;
        // In the first half of the waits: as many parts of the check as
        // are left after them reach every image.
        let waits = clean.waits.div_euclid(2);
        report(
            "image of a stopped task, later",
            &stopped,
            waits,
            |verdict, printed| verdict == Verdict::Halted && printed.ends_with("bad image\n"),
        )?;
    }
    Ok(failures)
}

/// What became of a changed bit in a scenario that prints `expected`
/// without it.
fn verdict(expected: &str, run: &Run) -> Verdict {
    let halted_at_once = || {
        let mut lines: Vec<_> = run.printed.lines().collect();
        let last = lines.pop();
        last.is_some_and(|last| HALTS.iter().any(|halt| last.starts_with(halt)))
            && lines.iter().zip(expected.lines()).all(|(a, b)| *a == b)
            && lines.len() <= expected.lines().count()
    };
    match run.success {
        None => Verdict::Hung,
        Some(true) if run.printed == expected => Verdict::Harmless,
        Some(false) if halted_at_once() => Verdict::Halted,
        Some(_) => Verdict::Unnoticed,
    }
}

/// Where what was printed leaves what was expected: the number of the line,
/// and the line that was printed there.
fn difference(expected: &str, printed: &str) -> String {
    let mut expected = expected.lines();
    for (number, line) in printed.lines().enumerate() {
        if expected.next() != Some(line) {
            return format!("line {} is `{line}`", number.saturating_add(1));
        }
    }
    format!("nothing after line {}", printed.lines().count())
}

/// Where the symbol `name` is, and how large it is, from what `llvm-nm`
/// prints: address, size if the symbol has one, kind and name on each line.
fn symbol(symbols: &str, name: &str) -> Result<Span> {
    let found = symbols.lines().find_map(|line| {
        let (line, _) = line.rsplit_once(' ').filter(|(_, found)| *found == name)?;
        // What is left is the address, perhaps the size, and the kind.
        let mut numbers = line.split(' ').filter(|part| part.len() > 1);
        let mut number = || u32::from_str_radix(numbers.next()?, 16).ok();
        Some(Span {
            base: number()?,
            bytes: number().unwrap_or(0),
        })
    });
    found.ok_or_else(|| format!("no symbol `{name}`").into())
}

/// The flash that the stamped program `program` takes: its image, and the
/// trailer of its code region.
fn flash(program: &Path) -> Result<Vec<Span>> {
    // Name, size and address of each section, in decimal.
    let sections = capture(
        &root(),
        &llvm_tool("llvm-size")?,
        &["-A", path_str(program)?],
    )?;
    let address = |section: &str| {
        sections.lines().find_map(|line| {
            let mut parts = line.split_whitespace();
            let (name, _, address) = (parts.next()?, parts.next()?, parts.next()?);
            (name == section).then(|| address.parse::<u32>().ok())?
        })
    };
    // An image starts with the vector table on Cortex-M, and with code
    // anywhere else.
    let base = address(".vector_table").or_else(|| address(".text"));
    let base = base.ok_or("a program has code")?;
    let trailer = address(".trailer").ok_or("a program has a trailer")?;
    let bytes = u32::try_from(fs::metadata(bytes_of(program))?.len())?;
    Ok([
        Span { base, bytes },
        Span {
            base: trailer,
            bytes: 8,
        },
    ]
    .into())
}

/// A scenario on a board, ready to be run: its programs, and where the
/// processor waits while no task runs.
struct System<'a> {
    board: &'a Board,
    /// Where the files of a run are. Campaigns that run at the same time
    /// have a directory each.
    dir: PathBuf,
    loaded: &'a Loaded,
    idle: u32,
    /// The memory in which the use of the kernel's stack is looked for: it
    /// ends at the top of the stack.
    stack: Span,
}

impl System<'_> {
    /// Runs the scenario, with `fault` if there is one.
    /// With `count`, the waits of the processor are counted all the way.
    fn run(&self, fault: Option<Fault>, count: bool) -> Result<Run> {
        let dir = &self.dir;
        fs::create_dir_all(dir)?;
        let (socket, output) = (dir.join("port"), dir.join("printed.txt"));
        if socket.exists() {
            fs::remove_file(&socket)?;
        }
        let file = File::create(&output)?;
        // The emulator waits for the debugger before the first instruction.
        let port = format!(
            "socket,path={},server=on,wait=off,id=port",
            path_str(&socket)?
        );
        let mut emulator = emulator(self.board, self.loaded)?
            .args(["-S", "-chardev", &port, "-gdb", "chardev:port"])
            .stdout(file.try_clone()?)
            .stderr(file)
            .spawn()
            .map_err(|error| format!("cannot run {}: {error}", self.board.runner))?;

        let driven = self.drive(&socket, fault, count);
        let success = match &driven {
            Ok((true, ..)) => Some(emulator.wait()?.success()),
            Ok((false, ..)) | Err(_) => {
                emulator.kill()?;
                emulator.wait()?;
                None
            }
        };
        let (_, waits, stack) = driven?;
        // The emulator complains that nothing waits while its clock does
        // not; that is not what the scenario prints.
        // A changed first stage may print anything, also what is no text.
        let printed = fs::read(&output)?;
        let printed = String::from_utf8_lossy(&printed);
        let printed = printed
            .lines()
            .filter(|line| !line.starts_with("qemu-system"));
        let printed = printed.map(|line| format!("{line}\n")).collect();
        Ok(Run {
            printed,
            success,
            waits,
            stack,
        })
    }

    /// Does through the debug port what `run` is asked. Returns whether the
    /// scenario ended, how many waits were seen, and, if they were counted
    /// all the way, the most stack that the kernel had used at one of them.
    fn drive(
        &self,
        socket: &Path,
        fault: Option<Fault>,
        count: bool,
    ) -> Result<(bool, usize, u32)> {
        let mut port = Port::open(socket)?;
        // Where the machine stops, and how often before the fault: whenever
        // the processor is about to wait, if the fault names no place.
        let (place, stops_at) = match fault {
            None => (self.idle, 0),
            Some(Fault::Bit(flip)) => (self.idle, flip.wait),
            Some(Fault::Setting(_, _, wait)) => (self.idle, wait),
            Some(Fault::Failure(place)) => (place, 1),
        };
        let (mut waits, mut stack) = (0, 0);
        if count || stops_at > 0 {
            port.ask(&format!("Z1,{place:x},2"))?;
            while count || waits < stops_at {
                match port.resume()? {
                    Stop::Breakpoint => waits = waits.saturating_add(1),
                    Stop::Ended => return Ok((true, waits, stack)),
                    Stop::Never => return Ok((false, waits, stack)),
                }
                if count {
                    stack = stack.max(self.used(&mut port)?);
                }
            }
            port.ask(&format!("z1,{place:x},2"))?;
        }
        if let Some(Fault::Failure(_)) = fault {
            let answer = port.ask(INTERRUPT)?;
            if answer != "OK" {
                return Err(format!("cannot make the interrupt come: {answer}").into());
            }
        }
        if let Some(Fault::Setting(setting, bit, _)) = fault {
            port.change(setting, bit)?;
        }
        if let Some(Fault::Bit(Flip { address, bit, .. })) = fault {
            let held = port.ask(&format!("m{address:x},1"))?;
            let held = u8::from_str_radix(&held, 16)
                .map_err(|_| format!("cannot read the byte at {address:#x}: {held}"))?;
            let changed = held ^ 1_u8.checked_shl(bit).ok_or("a byte has eight bits")?;
            let answer = port.ask(&format!("M{address:x},1:{changed:02x}"))?;
            if answer != "OK" {
                return Err(format!("cannot write the byte at {address:#x}: {answer}").into());
            }
        }
        Ok((port.resume()? == Stop::Ended, waits, stack))
    }

    /// How many bytes of the kernel's stack have been written to, as far as
    /// it is watched: from the lowest byte that is not zero, which is what
    /// the memory of the emulator holds before, to the top.
    fn used(&self, port: &mut Port) -> Result<u32> {
        // As many bytes as an answer of the debug port holds.
        const AT_ONCE: u32 = 1024;
        let Span { base, bytes } = self.stack;
        for offset in (0..bytes).step_by(AT_ONCE as usize) {
            let length = AT_ONCE.min(bytes.saturating_sub(offset));
            let address = base.saturating_add(offset);
            let held = port.ask(&format!("m{address:x},{length:x}"))?;
            if held.len() != length.saturating_mul(2) as usize {
                return Err(format!("cannot read the stack at {address:#x}: {held}").into());
            }
            if let Some(first) = held.as_bytes().chunks(2).position(|byte| byte != b"00") {
                let below = offset.saturating_add(u32::try_from(first)?);
                return Ok(bytes.saturating_sub(below));
            }
        }
        Ok(0)
    }
}

/// Why the emulator has stopped running the scenario, or that it has not.
#[derive(PartialEq, Eq)]
enum Stop {
    Breakpoint,
    Ended,
    Never,
}

/// The debug port of an emulator. It speaks the remote protocol of GDB: a
/// request is `$`, text, `#` and two digits of a sum, and so is its answer.
struct Port {
    stream: UnixStream,
    received: Vec<u8>,
}

impl Port {
    /// Connects to the port that an emulator is about to open at `socket`.
    fn open(socket: &Path) -> Result<Self> {
        let start = Instant::now();
        loop {
            match UnixStream::connect(socket) {
                Ok(stream) => {
                    stream.set_read_timeout(Some(PATIENCE))?;
                    return Ok(Self {
                        stream,
                        received: Vec::new(),
                    });
                }
                Err(error) if start.elapsed() > PATIENCE => {
                    return Err(format!("no debug port: {error}").into());
                }
                Err(_) => thread::sleep(Duration::from_millis(5)),
            }
        }
    }

    /// Sends a request and returns its answer, or `None` if none comes in
    /// time or the emulator has gone.
    fn exchange(&mut self, request: &str) -> Result<Option<String>> {
        let sum = request.bytes().fold(0_u8, u8::wrapping_add);
        write!(self.stream, "${request}#{sum:02x}")?;
        loop {
            let start = self.received.iter().position(|byte| *byte == b'$');
            let end = self.received.iter().position(|byte| *byte == b'#');
            if let (Some(start), Some(end)) = (start, end)
                && let Some(text) = self.received.get(start.saturating_add(1)..end)
                && self.received.len() >= end.saturating_add(3)
            {
                let answer = String::from_utf8_lossy(text).into_owned();
                self.received.clear();
                // An emulator that has just said that the scenario ended may
                // be gone before it is told that it was heard.
                let _ = self.stream.write_all(b"+");
                return Ok(Some(answer));
            }
            let mut chunk = [0; 256];
            match self.stream.read(&mut chunk) {
                Ok(0) | Err(_) => return Ok(None),
                Ok(length) => self.received.extend(chunk.iter().take(length)),
            }
        }
    }

    /// Sends a request that the emulator answers at once.
    fn ask(&mut self, request: &str) -> Result<String> {
        let answer = self.exchange(request)?;
        answer.ok_or_else(|| format!("the debug port does not answer `{request}`").into())
    }

    /// Changes a bit of a setting. Fails if the
    /// register does not hold the change.
    fn change(&mut self, setting: &Setting, bit: u32) -> Result {
        let Setting {
            region,
            read,
            write,
        } = setting;
        // The bytes of a word, the lowest first.
        let bytes = |word: u32| format!("{:08x}", word.swap_bytes());
        if let Some(region) = region {
            self.ask(&format!("M{MPU_RNR:x},4:{}", bytes(*region)))?;
        }
        let held = self.ask(read)?;
        let word = u32::from_str_radix(&held, 16)
            .map_err(|_| format!("cannot read a register by `{read}`: {held}"))?
            .swap_bytes();
        let changed = bytes(word ^ 1_u32.checked_shl(bit).ok_or("a word has 32 bits")?);
        self.ask(&format!("{write}{changed}"))?;
        let held = self.ask(read)?;
        if held == changed {
            Ok(())
        } else {
            Err(format!("`{write}{changed}` left {held}").into())
        }
    }

    /// Lets the machine run until it stops.
    fn resume(&mut self) -> Result<Stop> {
        Ok(match self.exchange("c")? {
            // The scenario has ended the emulation.
            Some(answer) if answer.starts_with('W') || answer.starts_with('X') => Stop::Ended,
            Some(_) => Stop::Breakpoint,
            None => Stop::Never,
        })
    }
}

/// Numbers that look random and are the same in every run, so that a run
/// can be repeated: xorshift, begun from the name of what is tested.
struct Dice(u64);

impl Dice {
    fn new(name: &str) -> Self {
        let seed = name.bytes().fold(0x9E37_79B9_7F4A_7C15_u64, |seed, byte| {
            (seed ^ u64::from(byte)).wrapping_mul(0x0100_0000_01B3)
        });
        Self(seed | 1)
    }

    /// A number below `limit`, or 0 if there is none.
    fn below(&mut self, limit: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.checked_rem(limit).unwrap_or(0)
    }

    /// A bit somewhere in `spans`, to be changed in one of the waits 1 to
    /// `waits`, or before the start if there are none.
    fn flip(&mut self, spans: &[Span], waits: usize) -> Flip {
        let total: u64 = spans.iter().map(|span| u64::from(span.bytes)).sum();
        let mut offset = self.below(total);
        let mut address = 0;
        for span in spans {
            if offset < u64::from(span.bytes) {
                address = span.base.wrapping_add(u32::try_from(offset).unwrap_or(0));
                break;
            }
            offset = offset.saturating_sub(u64::from(span.bytes));
        }
        Flip {
            wait: self.wait(waits),
            address,
            bit: u32::try_from(self.below(8)).unwrap_or(0),
        }
    }

    /// One of the waits 1 to `waits`, or 0 if there are none.
    fn wait(&mut self, waits: usize) -> usize {
        let wait = usize::try_from(self.below(waits as u64)).unwrap_or(0);
        wait.saturating_add(usize::from(waits > 0))
    }
}
