//! Which way the branches of the proven core went, in the images that the
//! scenarios run (ADR 0031, step 2).
//!
//! The emulator says where each block of instructions begins that it runs.
//! A block ends at a branch, so two blocks one after the other say which
//! way the branch between them went. The compiler's line table says which
//! branches come from the source of the core.
//!
//! This measures; it does not judge. A branch that only ever went one way
//! is either a failure that the proofs exclude or a case that no scenario
//! has, and telling the two apart is a person's work
//! (`docs/verification/compiler.md`).

use crate::{BOARDS, Board, SCENARIOS, Tampering};
use crate::{build_board, capture, each, emulator, llvm_tool, load, path_str, root};
use std::collections::{BTreeMap, HashSet};
use std::fmt::Write as _;
use std::io::{BufRead, BufReader};
use std::process::Stdio;
use std::{fs, thread, time::Duration};

/// The source that the measurement is about.
const CORE: &str = "crates/dertos-core/src/";

/// The scenario that is not measured: it runs for minutes without the
/// emulator's log and is not a system that ships.
const LEFT_OUT: &str = "selftest";

/// How long a scenario may run while the emulator logs every block.
const LIMIT: Duration = Duration::from_secs(900);

/// An instruction that a block ends at.
enum End {
    /// A branch on a condition, and where it goes if the condition holds.
    Conditional(u64),
    /// Any other instruction after which the next one need not follow.
    Other,
}

/// How `mnemonic` ends a block, if it does. A branch on a condition has
/// its target as the last address among its operands.
fn end(thumb: bool, mnemonic: &str, operands: &str) -> Option<End> {
    let name = mnemonic.trim_end_matches(".w").trim_end_matches(".n");
    let conditional = if thumb {
        const CONDITIONS: &[&str] = &[
            "eq", "ne", "hs", "lo", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt", "gt", "le",
            "cs", "cc",
        ];
        name == "cbz"
            || name == "cbnz"
            || name
                .strip_prefix('b')
                .is_some_and(|rest| CONDITIONS.contains(&rest))
    } else {
        name.starts_with('b') && name != "break"
    };
    if conditional {
        let target = operands.split("0x").nth(1)?;
        let digits: String = target.chars().take_while(char::is_ascii_hexdigit).collect();
        return u64::from_str_radix(&digits, 16).ok().map(End::Conditional);
    }
    let other = if thumb {
        matches!(
            name,
            "b" | "bl" | "blx" | "bx" | "svc" | "bkpt" | "udf" | "tbb" | "tbh"
        ) || operands.contains("pc")
    } else {
        matches!(
            name,
            "j" | "jal"
                | "jalr"
                | "jr"
                | "ret"
                | "call"
                | "tail"
                | "ecall"
                | "ebreak"
                | "mret"
                | "unimp"
        )
    };
    other.then_some(End::Other)
}

/// The instructions of the program `image` that end a block, by address:
/// how each ends it, where the next instruction is, and the line of the
/// source that it comes from.
fn ends(thumb: bool, image: &str) -> crate::Result<BTreeMap<u64, (End, u64, String)>> {
    let objdump = llvm_tool("llvm-objdump")?;
    let listing = capture(
        &root(),
        &objdump,
        &["-d", "-l", "--no-show-raw-insn", image],
    )?;
    let mut found = BTreeMap::new();
    let mut line = String::new();
    let mut last: Option<u64> = None;
    for text in listing.lines() {
        if let Some(source) = text.strip_prefix("; ") {
            source.clone_into(&mut line);
            continue;
        }
        let Some((address, rest)) = text.trim_start().split_once(':') else {
            continue;
        };
        let Ok(address) = u64::from_str_radix(address, 16) else {
            continue;
        };
        // The instruction before this one ends here.
        if let Some((_, next, _)) = last.and_then(|last| found.get_mut(&last)) {
            *next = address;
        }
        last = None;
        let mut parts = rest.trim_start().splitn(2, char::is_whitespace);
        let (Some(mnemonic), operands) = (parts.next(), parts.next().unwrap_or("")) else {
            continue;
        };
        if let Some(end) = end(thumb, mnemonic, operands) {
            found.insert(address, (end, 0, line.clone()));
            last = Some(address);
        }
    }
    Ok(found)
}

/// Which way the branches of one line went.
#[derive(Clone, Copy, Default)]
struct Ways {
    taken: bool,
    passed: bool,
}

/// The lines of the core that have a branch in the first stage or the
/// kernel of `scenario` on `board`, and which way those branches went
/// when the scenario ran.
fn measure(board: &Board, scenario: &str) -> crate::Result<BTreeMap<String, Ways>> {
    let thumb = board.target.starts_with("thumb");
    let system = load(board, scenario, Tampering::None)?;
    let mut ending = ends(thumb, path_str(&system.first)?)?;
    let kernel = system.programs.first().ok_or("a system has a kernel")?;
    ending.extend(ends(thumb, path_str(kernel)?)?);

    let mut emulator = emulator(board, &system)?
        .args(["-d", "exec,nochain"])
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|error| format!("cannot run {}: {error}", board.runner))?;
    let log = emulator.stderr.take().ok_or("the emulator has a log")?;
    // Two blocks, one after the other, each time once.
    let reader = thread::spawn(move || {
        let mut pairs = HashSet::new();
        let mut before = None;
        for line in BufReader::new(log).lines().map_while(Result::ok) {
            // `Trace 0: 0x... [.../<address>/.../...]`
            let address = line.strip_prefix("Trace").and_then(|rest| {
                let address = rest.split('[').nth(1)?.split('/').nth(1)?;
                u64::from_str_radix(address, 16).ok()
            });
            let Some(address) = address else { continue };
            if let Some(before) = before {
                pairs.insert((before, address));
            }
            before = Some(address);
        }
        pairs
    });
    let start = std::time::Instant::now();
    while emulator.try_wait()?.is_none() {
        if start.elapsed() > LIMIT {
            emulator.kill()?;
            emulator.wait()?;
            return Err(format!("{} {scenario}: no end after {LIMIT:?}", board.name).into());
        }
        thread::sleep(Duration::from_millis(50));
    }
    let pairs = reader.join().map_err(|_| "the log could not be read")?;

    let mut went: BTreeMap<u64, Ways> = BTreeMap::new();
    for (from, to) in pairs {
        // The block from `from` ends at the first such instruction, unless
        // the emulator cut it before: then `to` lies before that one.
        let Some((&at, (end, next, _))) = ending.range(from..).next() else {
            continue;
        };
        let End::Conditional(target) = end else {
            continue;
        };
        if from < to && to <= at {
            continue;
        }
        let ways = went.entry(at).or_default();
        ways.taken |= to == *target;
        ways.passed |= to == *next;
    }
    let mut lines: BTreeMap<String, Ways> = BTreeMap::new();
    for (at, (end, _, line)) in &ending {
        let Some(place) = line.split_once(CORE).map(|(_, place)| place) else {
            continue;
        };
        if matches!(end, End::Conditional(_)) {
            let ways = went.get(at).copied().unwrap_or_default();
            let line = lines.entry(place.to_owned()).or_default();
            line.taken |= ways.taken;
            line.passed |= ways.passed;
        }
    }
    Ok(lines)
}

/// Runs every scenario but one on every emulated board, or on the board of
/// the given name, with the emulator's log of blocks, and writes for each
/// board which lines of the core had branches that went both ways, one
/// way, or no way (`target/branches/<board>.md`).
pub fn check(board: Option<&str>) -> crate::Result {
    let boards: Vec<_> = BOARDS
        .iter()
        .filter(|b| board.is_none_or(|name| b.name == name))
        .collect();
    if boards.is_empty() {
        return Err("no such board".into());
    }
    let dir = root().join("target/branches");
    fs::create_dir_all(&dir)?;
    for board in boards {
        build_board(board)?;
        let scenarios: Vec<_> = SCENARIOS.iter().filter(|s| **s != LEFT_OUT).collect();
        let measured = each(&scenarios, |_, scenario| measure(board, scenario))?;
        let mut lines: BTreeMap<String, Ways> = BTreeMap::new();
        for (place, ways) in measured.into_iter().flatten() {
            let line = lines.entry(place).or_default();
            line.taken |= ways.taken;
            line.passed |= ways.passed;
        }
        let count = |f: fn(&Ways) -> bool| lines.values().filter(|ways| f(ways)).count();
        let both = count(|w| w.taken && w.passed);
        let never = count(|w| !w.taken && !w.passed);
        let one = count(|w| w.taken != w.passed);
        let mut report = format!(
            "# Branches of the core on {}\n\n{} lines of the core have a branch on a condition in \
             the first stage or a kernel. Both ways: {both}. One way: {one}. No way: {never}.\n\n",
            board.name,
            lines.len()
        );
        for (place, ways) in &lines {
            let way = match (ways.taken, ways.passed) {
                (true, true) => continue,
                (true, false) => "only taken",
                (false, true) => "never taken",
                (false, false) => "not reached",
            };
            writeln!(report, "- `{place}`: {way}")?;
        }
        fs::write(dir.join(board.name).with_extension("md"), report)?;
        println!(
            "{}: {} lines of the core with a branch; both ways {both}, one way {one}, no way {never}",
            board.name,
            lines.len()
        );
    }
    Ok(())
}
