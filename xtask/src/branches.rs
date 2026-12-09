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

use crate::{BOARDS, Board, REFUSED, SCENARIOS, Tampering, layout};
use crate::{FIRST, build_board, capture, each, emulator, llvm_tool, load, path_str, root};
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fmt::Write as _;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::io::{BufRead, BufReader};
use std::process::Stdio;
use std::time::{Duration, Instant};
use std::{fs, thread};

/// The source that the measurement is about.
const CORE: &str = "crates/dertos-core/src/";

/// The scenario that is measured only when it is named: it is not a
/// system that ships, and with the emulator's log it runs for longer than
/// the limit below.
const LEFT_OUT: &str = "selftest";

/// What a branch of a kernel is marked with.
const KERNEL: &str = "kernel";

/// How long a scenario may run while the emulator logs every block.
const LIMIT: Duration = Duration::from_secs(900);

/// How long the scenario may run that is named alone.
const LIMIT_ALONE: Duration = Duration::from_secs(6 * 3600);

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

/// A piece of machine code that can be the same in several programs: the
/// name of a function, and a number made of its instructions with the
/// addresses left out that depend on where the program lies.
type Code = (String, u64);

/// An instruction that ends a block: how it ends it, where the next
/// instruction is, the function it is in and how far into it, the line of
/// the source that it comes from, and how the disassembler writes it.
struct Ending {
    end: End,
    next: u64,
    code: Code,
    offset: u64,
    line: String,
    text: String,
}

/// `text` of an instruction of the function from `start` to `end`, with
/// every address inside the function as a distance from its start, every
/// other address left out, and no names of places.
fn placeless(text: &str, start: u64, end: u64) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = rest.find(['<', '0']) {
        out.push_str(&rest[..at]);
        rest = &rest[at..];
        if let Some(name) = rest.strip_prefix('<') {
            rest = name.split_once('>').map_or("", |(_, after)| after);
        } else if let Some(number) = rest.strip_prefix("0x") {
            let digits = number.bytes().take_while(u8::is_ascii_hexdigit).count();
            let value = u64::from_str_radix(&number[..digits], 16).unwrap_or(u64::MAX);
            if (start..end).contains(&value) {
                out.push_str(&format!("@{}", value.wrapping_sub(start)));
            } else if value < 0x1000 {
                out.push_str(&rest[..digits.saturating_add(2)]);
            } else {
                out.push('*');
            }
            rest = &number[digits..];
        } else {
            out.push('0');
            rest = &rest[1..];
        }
    }
    out + rest
}

/// An instruction: its address, how the disassembler writes it, and the
/// line of the source that it comes from.
type Instruction = (u64, String, String);

/// The instructions of the program `image` that end a block, by address.
fn ends(thumb: bool, image: &str) -> crate::Result<BTreeMap<u64, Ending>> {
    let objdump = llvm_tool("llvm-objdump")?;
    let arguments = ["-d", "-l", "--no-show-raw-insn", "--demangle", image];
    let listing = capture(&root(), &objdump, &arguments)?;
    // The functions: name, and each instruction with the line it is from.
    let mut functions: Vec<(String, Vec<Instruction>)> = Vec::new();
    let mut line = String::new();
    for text in listing.lines() {
        if let Some(source) = text.strip_prefix("; ") {
            source.clone_into(&mut line);
            continue;
        }
        // `<address> <name>:`
        if let Some(head) = text.strip_suffix(">:") {
            if let Some((_, name)) = head.split_once(" <") {
                functions.push((name.to_owned(), Vec::new()));
            }
            continue;
        }
        let Some((address, rest)) = text.trim_start().split_once(':') else {
            continue;
        };
        let (Ok(address), Some((_, instructions))) =
            (u64::from_str_radix(address, 16), functions.last_mut())
        else {
            continue;
        };
        let text = rest.split_whitespace().collect::<Vec<_>>().join(" ");
        instructions.push((address, text, line.clone()));
    }
    let mut found = BTreeMap::new();
    for (name, instructions) in functions {
        let (Some(first), Some(last)) = (instructions.first(), instructions.last()) else {
            continue;
        };
        let (start, past) = (first.0, last.0.saturating_add(1));
        let mut hasher = DefaultHasher::new();
        for (address, text, _) in &instructions {
            (address.wrapping_sub(start), placeless(text, start, past)).hash(&mut hasher);
        }
        let code = (name, hasher.finish());
        let following = instructions.iter().skip(1).map(|next| next.0).chain([0]);
        for ((address, text, line), next) in instructions.iter().zip(following) {
            let mut parts = text.splitn(2, ' ');
            let (Some(mnemonic), operands) = (parts.next(), parts.next().unwrap_or("")) else {
                continue;
            };
            if let Some(end) = self::end(thumb, mnemonic, operands) {
                let ending = Ending {
                    end,
                    next,
                    code: code.clone(),
                    offset: address.wrapping_sub(start),
                    line: line.clone(),
                    text: placeless(text, start, past),
                };
                found.insert(*address, ending);
            }
        }
    }
    Ok(found)
}

/// Which way a branch went.
#[derive(Clone, Copy, Default)]
struct Ways {
    taken: bool,
    passed: bool,
}

impl Ways {
    fn join(&mut self, other: Self) {
        self.taken |= other.taken;
        self.passed |= other.passed;
    }

    fn both(self) -> bool {
        self.taken && self.passed
    }

    fn none(self) -> bool {
        !self.taken && !self.passed
    }

    fn name(self) -> &'static str {
        match (self.taken, self.passed) {
            (true, true) => "both ways",
            (true, false) => "only taken",
            (false, true) => "never taken",
            (false, false) => "not reached",
        }
    }
}

/// A branch of the core: whether it is in the first stage or a kernel, the
/// code it is in, and how far into that.
type Branch = (&'static str, Code, u64);

/// What is known of a branch: its line in the core, how the disassembler
/// writes it, and which way it went.
type Known = (String, String, Ways);

/// The pairs of blocks, one run after the other, in a run of `system`.
fn pairs(
    board: &Board,
    name: &str,
    system: &crate::Loaded,
    limit: Duration,
) -> crate::Result<HashSet<(u64, u64)>> {
    let mut emulator = emulator(board, system)?
        .args(["-d", "exec,nochain"])
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|error| format!("cannot run {}: {error}", board.runner))?;
    let log = emulator.stderr.take().ok_or("the emulator has a log")?;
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
    let start = Instant::now();
    while emulator.try_wait()?.is_none() {
        if start.elapsed() > limit {
            emulator.kill()?;
            emulator.wait()?;
            return Err(format!("{} {name}: no end after {limit:?}", board.name).into());
        }
        thread::sleep(Duration::from_millis(50));
    }
    reader
        .join()
        .map_err(|_| "the log could not be read".into())
}

/// The branches of the core in the first stage and the kernels of
/// `scenario` on `board`, and which way each went when the scenario ran,
/// as it is and with each thing done to it that the first stage must
/// refuse.
fn measure(
    board: &Board,
    scenario: &str,
    limit: Duration,
) -> crate::Result<BTreeMap<Branch, Known>> {
    let thumb = board.target.starts_with("thumb");
    let system = load(board, scenario, Tampering::None)?;
    let mut programs = vec![(FIRST, system.first.clone())];
    let mut systems = vec![scenario];
    if scenario == layout::UPDATE.0 {
        systems.push(layout::UPDATE.1);
    }
    for name in systems {
        let system = load(board, name, Tampering::None)?;
        let kernel = system.programs.first().ok_or("a system has a kernel")?;
        programs.push((KERNEL, kernel.clone()));
    }
    let mut ending = BTreeMap::new();
    for (kind, program) in &programs {
        for (at, ending_at) in ends(thumb, path_str(program)?)? {
            ending.insert(at, (*kind, ending_at));
        }
    }

    let mut seen = pairs(board, scenario, &system, limit)?;
    // A tampered run writes the files of its scenario anew, so it comes
    // after it and not beside it.
    for (name, of, tampering) in REFUSED.iter().filter(|(_, of, _)| *of == scenario) {
        seen.extend(pairs(board, name, &load(board, of, *tampering)?, limit)?);
    }

    let mut went: BTreeMap<u64, Ways> = BTreeMap::new();
    for (from, to) in seen {
        // The block from `from` ends at the first such instruction, unless
        // the emulator cut it before: then `to` lies before that one.
        let Some((&at, (_, ending))) = ending.range(from..).next() else {
            continue;
        };
        let End::Conditional(target) = ending.end else {
            continue;
        };
        if from < to && to <= at {
            continue;
        }
        let ways = went.entry(at).or_default();
        ways.taken |= to == target;
        ways.passed |= to == ending.next;
    }
    let mut branches = BTreeMap::new();
    for (at, (kind, ending)) in ending {
        let Some((_, place)) = ending.line.split_once(CORE) else {
            continue;
        };
        if matches!(ending.end, End::Conditional(_)) {
            let ways = went.get(&at).copied().unwrap_or_default();
            let branch = (kind, ending.code, ending.offset);
            branches.insert(branch, (place.to_owned(), ending.text, ways));
        }
    }
    Ok(branches)
}

/// Runs every scenario but one, or only the one named, on every emulated
/// board, or on the board of the given name, with the emulator's log of
/// blocks, and writes for each board which branches of the core went both
/// ways, one way, or no way (`target/branches/<board>.md`, or
/// `<board>-<scenario>.md`).
pub fn check(board: Option<&str>, only: Option<&str>) -> crate::Result {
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
        let scenarios: Vec<_> = SCENARIOS
            .iter()
            .filter(|s| match only {
                Some(only) => **s == only,
                None => **s != LEFT_OUT && **s != layout::UPDATE.1,
            })
            .collect();
        let limit = if only.is_some() { LIMIT_ALONE } else { LIMIT };
        let measured = each(&scenarios, |_, scenario| measure(board, scenario, limit))?;
        // The first stage is the same program in every scenario, and a
        // function of a kernel is often the same code in several: there
        // its branches are the same branches.
        let mut branches: BTreeMap<Branch, Known> = BTreeMap::new();
        let mut kernels: BTreeMap<&Code, BTreeSet<&str>> = BTreeMap::new();
        for (scenario, measured) in scenarios.iter().zip(&measured) {
            for (kind, code, _) in measured.keys() {
                if *kind == KERNEL {
                    kernels.entry(code).or_default().insert(scenario);
                }
            }
        }
        for (branch, known) in measured.iter().flatten() {
            match branches.get_mut(branch) {
                Some((_, _, ways)) => ways.join(known.2),
                None => drop(branches.insert(branch.clone(), known.clone())),
            }
        }
        let wherein = |kind: &str, code: &Code| {
            let scenarios = kernels
                .get(code)
                .map(|of| of.iter().copied().collect::<Vec<_>>());
            match scenarios {
                Some(of) if kind == KERNEL => {
                    format!("`{}` in the kernel of {}", code.0, of.join(", "))
                }
                _ => format!("`{}` in the first stage", code.0),
            }
        };
        let mut lines: BTreeMap<&str, Ways> = BTreeMap::new();
        for (place, _, ways) in branches.values() {
            lines.entry(place).or_default().join(*ways);
        }
        let count = |all: &mut dyn Iterator<Item = Ways>| {
            let all: Vec<_> = all.collect();
            let both = all.iter().filter(|ways| ways.both()).count();
            let none = all.iter().filter(|ways| ways.none()).count();
            let one = all.iter().filter(|w| w.taken != w.passed).count();
            format!(
                "{}: both ways {both}, one way {one}, not reached {none}",
                all.len()
            )
        };
        let by_branch = count(&mut branches.values().map(|known| known.2));
        let by_line = count(&mut lines.values().copied());
        let mut report = format!(
            "# Branches of the core on {}\n\nBranches on a condition that come from the source \
             of the core, in the first stage and the kernels.\n\n- Branches {by_branch}.\n- \
             Lines of the source {by_line}.\n",
            board.name
        );
        let mut codes: BTreeMap<String, Vec<Ways>> = BTreeMap::new();
        for ((kind, code, _), known) in &branches {
            codes.entry(wherein(kind, code)).or_default().push(known.2);
        }
        report.push_str("\n## By function\n\n");
        for (code, ways) in codes {
            writeln!(report, "- {code}: {}", count(&mut ways.into_iter()))?;
        }
        report.push_str("\n## Branches that did not go both ways, by line\n");
        let open: BTreeSet<&str> = branches
            .values()
            .filter(|known| !known.2.both())
            .map(|known| known.0.as_str())
            .collect();
        for line in open {
            writeln!(report, "\n### `{line}`: {}\n", lines[line].name())?;
            for ((kind, code, offset), (place, text, ways)) in &branches {
                if place == line && !ways.both() {
                    let code = wherein(kind, code);
                    writeln!(report, "- {code}, at {offset}, `{text}`: {}", ways.name())?;
                }
            }
        }
        let name = only.map_or_else(
            || board.name.to_owned(),
            |only| format!("{}-{only}", board.name),
        );
        fs::write(dir.join(name).with_extension("md"), report)?;
        println!("{}: branches {by_branch}", board.name);
        println!("{}: lines {by_line}", board.name);
    }
    Ok(())
}
