//! A bound on the kernel's stack, read from the images that are built
//! (ADR 0025).
//!
//! The kernel is entered through two compiled functions: `dertos_init`,
//! once, and `dertos_trap`, at every trap. This check disassembles each
//! kernel image and reads two things of every function: how far it lowers
//! the stack pointer, and which functions it reaches. The deepest chain of
//! calls from each of the two, with what the code around them and the
//! processor put on the stack, is the bound.
//!
//! A first stage is bounded the same way: it has the same two entries, and
//! its stack ends where it leaves for the kernel.
//!
//! The check fails if a chain has no end, if an instruction on it jumps to
//! an address that is computed and is not a return, if one changes the
//! stack pointer in a way that is not known here, or if the bound is more
//! than the memory that the layout leaves for the stack, or than
//! [`BUDGET`].

use std::collections::{BTreeMap, BTreeSet};

use crate::{BOARDS, Board, FIRST, SCENARIOS, build_board, capture, llvm_tool, privileged, root};

/// The most stack that the kernel of a scenario may need, in bytes. The
/// emulated machines leave the kernel megabytes, so this limit is what
/// notices a step change there. The kernel of the largest scenario, with
/// six tasks, needs 2.4 KiB on Cortex-M and 4.4 KiB on RISC-V, most of it
/// to start.
const BUDGET: u64 = 5 * 1024;

/// The two functions through which the kernel is entered.
const INIT: &str = "dertos_init";
const TRAP: &str = "dertos_trap";

/// The function that a Cortex-M processor may call on top of either, at any
/// time: what an image does when the hardware reports a failure (ADR 0038).
const NMI: &str = "dertos_nmi";

/// The function with which a first stage leaves for the kernel that it has
/// checked (ADR 0029). Its stack ends there: the kernel sets the stack
/// pointer anew, and has a bound of its own.
const ENTER: &str = "dertos_enter";

const COMPUTED: &str = "jumps to an address that is computed";
const UNKNOWN: &str = "changes the stack pointer in a way that this check does not know";

/// The architecture of a board: how its instructions read, and what its
/// trap entry, which is written by hand, and the processor put on the
/// kernel's stack.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Arch {
    CortexM,
    RiscV,
}

/// What a Cortex-M processor saves on the stack when it takes an
/// exception: eight words, and one more where it has to bring the stack
/// pointer to a multiple of eight.
const EXCEPTION: u64 = 36;

impl Arch {
    fn of(board: &Board) -> Self {
        if board.target.starts_with("thumb") {
            Self::CortexM
        } else {
            Self::RiscV
        }
    }

    /// The bytes on the kernel's stack when `dertos_trap` is called.
    ///
    /// Cortex-M: what the processor saved of the idle loop, which stays
    /// there while tasks run, and the ten words that the trap entry pushes.
    /// RISC-V: the 32 words that the trap entry saves; the idle loop leaves
    /// nothing.
    const fn before_trap(self) -> u64 {
        match self {
            Self::CortexM => EXCEPTION + 40,
            Self::RiscV => 128,
        }
    }

    /// The bytes that the processor can add when the kernel itself fails.
    ///
    /// Cortex-M: what it saves for the fault, which ends in a loop that
    /// uses no stack, and for an interrupt that cannot be held back, before
    /// its handler (`NMI`) runs. RISC-V: nothing, the trap entry stops
    /// before it uses the stack.
    const fn failure(self) -> u64 {
        match self {
            Self::CortexM => 2 * EXCEPTION,
            Self::RiscV => 0,
        }
    }

    /// How many bytes the instruction lowers the stack pointer by. `direct`
    /// says that the disassembler names where the instruction leads.
    fn lowers(self, mnemonic: &str, operands: &str, direct: bool) -> Result<u64, &'static str> {
        match self {
            Self::CortexM => cortex_m(mnemonic, operands, direct),
            Self::RiscV => riscv(mnemonic, operands, direct),
        }
    }
}

/// A number as the disassembler prints it: `#0x10`, `#-4`, `-0x80`, `128`.
fn number(text: &str) -> Option<i64> {
    let text = text.trim().trim_start_matches('#');
    let (negative, digits) = match text.strip_prefix('-') {
        Some(digits) => (true, digits),
        None => (false, text),
    };
    let value = match digits.strip_prefix("0x") {
        Some(hex) => i64::from_str_radix(hex, 16).ok()?,
        None => digits.parse().ok()?,
    };
    Some(if negative {
        value.checked_neg()?
    } else {
        value
    })
}

/// What a change of the stack pointer by `change` lowers it by.
fn lowered(change: Option<i64>) -> Result<u64, &'static str> {
    Ok(change.ok_or(UNKNOWN)?.min(0).unsigned_abs())
}

/// The number of registers in a list like `{r4, r5, lr}`.
fn registers(operands: &str) -> u64 {
    let list = operands.split_once('{').map_or("", |(_, list)| list);
    list.split(',').count() as u64
}

fn cortex_m(mnemonic: &str, operands: &str, direct: bool) -> Result<u64, &'static str> {
    let first = operands.split(',').next().unwrap_or_default().trim();
    // Jumps: a table, a register, or a value written to the program
    // counter. A return is `bx lr`, or a `pop` that includes `pc`.
    if matches!(mnemonic, "tbb" | "tbh") || first == "pc" {
        return Err(COMPUTED);
    }
    if mnemonic.starts_with("bx") || mnemonic.starts_with("blx") {
        return if direct || operands.trim() == "lr" {
            Ok(0)
        } else {
            Err(COMPUTED)
        };
    }
    // Registers saved and restored.
    if mnemonic.starts_with("push") {
        return Ok(registers(operands).saturating_mul(4));
    }
    if mnemonic.contains("push") || (mnemonic.starts_with("msr") && first == "msp") {
        return Err(UNKNOWN);
    }
    if mnemonic.contains("pop") {
        return Ok(0);
    }
    if operands.contains("sp!") {
        return match mnemonic {
            _ if mnemonic.starts_with("stmdb") => Ok(registers(operands).saturating_mul(4)),
            _ if mnemonic.starts_with("ldm") => Ok(0),
            _ => Err(UNKNOWN),
        };
    }
    // One register saved or restored: `str r8, [sp, #-4]!`, and
    // `ldr r8, [sp], #4`.
    if let Some((_, change)) = operands.split_once("[sp, ")
        && let Some(change) = change.strip_suffix("]!")
    {
        return lowered(number(change));
    }
    if let Some((_, change)) = operands.split_once("[sp], ") {
        return lowered(number(change));
    }
    if first != "sp" {
        return Ok(0);
    }
    // `sub sp, #16`, `sub.w sp, sp, #16`, and the same with `add`.
    let by = || {
        let rest = operands.split_once(", ").map_or("", |(_, rest)| rest);
        number(rest.strip_prefix("sp, ").unwrap_or(rest)).filter(|by| *by >= 0)
    };
    match mnemonic.split('.').next().unwrap_or_default() {
        "sub" | "subw" | "subs" => lowered(by().and_then(i64::checked_neg)),
        "add" | "addw" | "adds" => lowered(by()),
        // These read the stack pointer, or write to where it points.
        "cmp" | "cmn" | "tst" | "teq" => Ok(0),
        base if ["str", "stm", "ldm"]
            .iter()
            .any(|reads| base.starts_with(reads)) =>
        {
            Ok(0)
        }
        _ => Err(UNKNOWN),
    }
}

fn riscv(mnemonic: &str, operands: &str, direct: bool) -> Result<u64, &'static str> {
    const BRANCHES: &[&str] = &[
        "beq", "bne", "blt", "bge", "bltu", "bgeu", "beqz", "bnez", "blez", "bgez", "bltz", "bgtz",
        "bgt", "ble", "bgtu", "bleu",
    ];
    let mnemonic = mnemonic.strip_prefix("c.").unwrap_or(mnemonic);
    // A return is printed as `ret`.
    if matches!(mnemonic, "jr" | "jalr") && !direct {
        return Err(COMPUTED);
    }
    let mut parts = operands.split(", ");
    if parts.next() != Some("sp") {
        return Ok(0);
    }
    match (mnemonic, parts.next()) {
        ("addi", Some("sp")) => lowered(parts.next().and_then(number)),
        // These read the stack pointer.
        ("sb" | "sh" | "sw", _) => Ok(0),
        _ if BRANCHES.contains(&mnemonic) => Ok(0),
        _ => Err(UNKNOWN),
    }
}

/// What the check needs of a function.
#[derive(Debug, Default, PartialEq)]
struct Function {
    /// By how much it lowers the stack pointer: the sum of all its
    /// instructions that lower it.
    frame: u64,
    /// The other functions that its instructions lead to.
    reaches: BTreeSet<String>,
    /// Its first instruction that the check cannot follow, and why.
    problem: Option<String>,
}

type Functions = BTreeMap<String, Function>;

/// The name in a line like `00000224 <dertos_svcall>:`, with which a
/// function begins.
fn header(line: &str) -> Option<&str> {
    let (address, name) = line.strip_suffix(">:")?.split_once(" <")?;
    address
        .bytes()
        .all(|b| b.is_ascii_hexdigit())
        .then_some(name)
}

/// The mnemonic of a line like `   256:   msr psp, r1`, and the rest of it.
fn instruction(line: &str) -> Option<(&str, &str)> {
    let (address, text) = line.split_once(':')?;
    let address = address.trim();
    let hex = !address.is_empty() && address.bytes().all(|b| b.is_ascii_hexdigit());
    let text = text.trim();
    let (mnemonic, rest) = text.split_once(char::is_whitespace).unwrap_or((text, ""));
    (hex && !mnemonic.is_empty()).then_some((mnemonic, rest.trim()))
}

/// The function that the disassembler names at the end of an instruction:
/// `stop` in `bl 0x1e00 <stop+0x10>   @ imm = #0x3c2`.
fn target(rest: &str) -> Option<&str> {
    let (_, name) = rest.split_once('<')?;
    let (name, _) = name.rsplit_once('>')?;
    Some(match name.rsplit_once("+0x") {
        Some((name, offset)) if offset.bytes().all(|b| b.is_ascii_hexdigit()) => name,
        _ => name,
    })
}

/// Reads the functions of a disassembly.
fn functions(arch: Arch, listing: &str) -> Result<Functions, String> {
    let mut functions = Functions::new();
    let mut name = "";
    for line in listing.lines() {
        if let Some(begins) = header(line) {
            name = begins;
            if functions
                .insert(name.to_owned(), Function::default())
                .is_some()
            {
                return Err(format!("two functions are called {name}"));
            }
        } else if let Some((mnemonic, rest)) = instruction(line)
            && let Some(function) = functions.get_mut(name)
            && name != ENTER
        {
            let target = target(rest);
            // What follows `@` is a comment of the disassembler.
            let operands = rest.split('@').next().unwrap_or_default().trim();
            match arch.lowers(mnemonic, operands, target.is_some()) {
                Ok(bytes) => function.frame = function.frame.saturating_add(bytes),
                Err(why) => {
                    let problem = || format!("`{mnemonic} {operands}` in {name} {why}");
                    function.problem.get_or_insert_with(problem);
                }
            }
            if let Some(target) = target.filter(|target| *target != name) {
                function.reaches.insert(target.to_owned());
            }
        }
    }
    Ok(functions)
}

/// The most stack that a call of `name` takes, and the chain of functions
/// that takes it. `path` is the chain that led here.
fn deepest<'a>(
    functions: &'a Functions,
    name: &'a str,
    path: &mut Vec<&'a str>,
    known: &mut BTreeMap<&'a str, (u64, Vec<&'a str>)>,
) -> Result<(u64, Vec<&'a str>), String> {
    if let Some(found) = known.get(name) {
        return Ok(found.clone());
    }
    // What is no function is data, to which no call leads.
    let Some(function) = functions.get(name) else {
        return Ok((0, Vec::new()));
    };
    if let Some(problem) = &function.problem {
        return Err(problem.clone());
    }
    if path.contains(&name) {
        return Err(format!("{name} calls itself, through {}", path.join(", ")));
    }
    path.push(name);
    let mut below = (0, Vec::new());
    for callee in &function.reaches {
        let found = deepest(functions, callee, path, known)?;
        if found.0 > below.0 {
            below = found;
        }
    }
    path.pop();
    let chain = [name].into_iter().chain(below.1).collect();
    let found = (function.frame.saturating_add(below.0), chain);
    known.insert(name, found.clone());
    Ok(found)
}

/// What the kernel whose disassembly is `listing` needs at most: to
/// start, and at a trap; and the chain of functions that needs the more of
/// the two.
fn bound(arch: Arch, listing: &str) -> Result<(u64, u64, Vec<String>), String> {
    let functions = functions(arch, listing)?;
    let mut known = BTreeMap::new();
    let (nmi, _) = deepest(&functions, NMI, &mut Vec::new(), &mut known)?;
    let failure = arch.failure().saturating_add(nmi);
    let mut from = |entry, before: u64| {
        if functions.contains_key(entry) {
            let (bytes, chain) = deepest(&functions, entry, &mut Vec::new(), &mut known)?;
            Ok((bytes.saturating_add(before).saturating_add(failure), chain))
        } else {
            Err(format!("the image has no {entry}"))
        }
    };
    let (start, trap) = (from(INIT, 0)?, from(TRAP, arch.before_trap())?);
    let chain = if start.0 > trap.0 { start.1 } else { trap.1 };
    Ok((
        start.0,
        trap.0,
        chain.into_iter().map(str::to_owned).collect(),
    ))
}

/// The address of `symbol` in the output of `llvm-nm`.
fn address(symbols: &str, symbol: &str) -> crate::Result<u64> {
    let found = symbols.lines().find_map(|line| {
        let mut parts = line.split_whitespace();
        let address = parts.next()?;
        (parts.nth(1)? == symbol).then(|| u64::from_str_radix(address, 16).ok())?
    });
    Ok(found.ok_or_else(|| format!("no symbol {symbol}"))?)
}

/// The disassembly of the program `image`.
fn listing(image: &str) -> crate::Result<String> {
    let objdump = llvm_tool("llvm-objdump")?;
    capture(
        &root(),
        &objdump,
        &["-d", "--no-show-raw-insn", "--demangle", image],
    )
}

/// The most bytes of stack that the kernel `image` for `board` needs.
pub fn needed(board: &Board, image: &str) -> crate::Result<u64> {
    let (start, trap, _) = bound(Arch::of(board), &listing(image)?)?;
    Ok(start.max(trap))
}

/// The kernel of every scenario and the first stage, on every board or on
/// the board of the given name, need no more stack than they have, and no
/// more than [`BUDGET`].
pub fn check(board: Option<&str>) -> crate::Result {
    let nm = llvm_tool("llvm-nm")?;
    let mut problems = Vec::new();
    let boards = BOARDS.iter();
    let mut boards = boards.filter(|b| board.is_none_or(|name| b.name == name));
    if boards.clone().next().is_none() {
        return Err("no such board".into());
    }
    for board in &mut boards {
        build_board(board)?;
        let arch = Arch::of(board);
        let mut worst = (0, Vec::new());
        // The self-test is no kernel: it runs the reference model, once,
        // and starts no task.
        let kernels = SCENARIOS.iter().filter(|scenario| **scenario != "selftest");
        for scenario in kernels.chain([&FIRST]) {
            let image = privileged(board, scenario)?.display().to_string();
            let (start, trap, chain) = match bound(arch, &listing(&image)?) {
                Ok(found) => found,
                Err(problem) => {
                    problems.push(format!("{} {scenario}: {problem}", board.name));
                    continue;
                }
            };
            let bytes = start.max(trap);
            let symbols = capture(&root(), &nm, &[&image])?;
            let top = address(&symbols, "__stack_top")?;
            let room = top.saturating_sub(address(&symbols, "__ebss")?);
            println!(
                "{:<12} {scenario:<10} {bytes:>5} bytes of stack: {start} to start, {trap} at a trap",
                board.name
            );
            for (limit, what) in [(room, "that the layout leaves"), (BUDGET, "of the budget")] {
                if bytes > limit {
                    problems.push(format!(
                        "{} {scenario}: {bytes} bytes of stack, more than the {limit} {what}",
                        board.name
                    ));
                }
            }
            if bytes > worst.0 {
                worst = (bytes, chain);
            }
        }
        println!("{:<12} the deepest: {}", board.name, worst.1.join(", "));
    }
    if problems.is_empty() {
        Ok(())
    } else {
        Err(format!(
            "the kernel's stack has no bound that holds:\n{}",
            problems.join("\n")
        )
        .into())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cortex_m_instructions_that_lower_the_stack_pointer_are_counted() {
        let lowers = |mnemonic, operands| cortex_m(mnemonic, operands, false);
        assert_eq!(lowers("push", "{r4, r5, r6, r7, lr}"), Ok(20));
        assert_eq!(
            lowers("push.w", "{r1, r2, r4, r5, r6, r7, r8, r9, r10, r11}"),
            Ok(40)
        );
        assert_eq!(lowers("sub", "sp, #0x10"), Ok(16));
        assert_eq!(lowers("sub.w", "sp, sp, #0x568"), Ok(0x568));
        assert_eq!(lowers("subw", "sp, sp, #0x4a4"), Ok(0x4a4));
        assert_eq!(lowers("str", "r8, [sp, #-0x4]!"), Ok(4));
        assert_eq!(lowers("stmdb", "sp!, {r4, r5}"), Ok(8));
    }

    #[test]
    fn cortex_m_instructions_that_raise_or_read_the_stack_pointer_count_nothing() {
        let lowers = |mnemonic, operands| cortex_m(mnemonic, operands, false);
        for (mnemonic, operands) in [
            ("pop", "{r4, r5, r6, r7, pc}"),
            ("pop.w", "{r4, r5}"),
            ("poplo", "{r4, pc}"),
            ("add", "sp, #0x10"),
            ("addw", "sp, sp, #0x4a4"),
            ("ldr", "r11, [sp], #0x4"),
            ("ldm.w", "sp!, {r4, r5}"),
            ("stm.w", "sp, {r0, r1, r2}"),
            ("str", "r0, [sp, #0x8]"),
            ("ldr", "r0, [sp, #0x8]"),
            ("mov", "r1, sp"),
            ("add", "r0, sp, #0x8"),
            ("cmp", "sp, r0"),
            ("msr", "psp, r1"),
            ("bx", "lr"),
            ("movs", "r0, #0x2"),
        ] {
            assert_eq!(lowers(mnemonic, operands), Ok(0), "{mnemonic} {operands}");
        }
    }

    #[test]
    fn cortex_m_instructions_that_the_check_cannot_follow_are_refused() {
        let lowers = |mnemonic, operands| cortex_m(mnemonic, operands, false);
        for (mnemonic, operands) in [
            ("blx", "r12"),
            ("bx", "r3"),
            ("tbb", "[pc, r0]"),
            ("tbh", "[pc, r0, lsl #1]"),
            ("mov", "pc, r0"),
            ("ldr", "pc, [sp], #0x4"),
        ] {
            assert_eq!(
                lowers(mnemonic, operands),
                Err(COMPUTED),
                "{mnemonic} {operands}"
            );
        }
        for (mnemonic, operands) in [
            ("mov", "sp, r7"),
            ("sub", "sp, r4"),
            ("sub.w", "sp, r7, #0x8"),
            ("add", "sp, r4"),
            ("ldr", "sp, [r0]"),
            ("vpush", "{d8, d9}"),
            ("msr", "msp, r0"),
            ("str", "r0, [sp, r1]!"),
        ] {
            assert_eq!(
                lowers(mnemonic, operands),
                Err(UNKNOWN),
                "{mnemonic} {operands}"
            );
        }
        // A call that the disassembler names is none to a computed address.
        assert_eq!(cortex_m("blx", "0x1e00", true), Ok(0));
    }

    #[test]
    fn riscv_instructions_that_lower_the_stack_pointer_are_counted() {
        let lowers = |mnemonic, operands| riscv(mnemonic, operands, false);
        assert_eq!(lowers("addi", "sp, sp, -0x80"), Ok(128));
        assert_eq!(lowers("addi", "sp, sp, -16"), Ok(16));
        assert_eq!(lowers("c.addi16sp", "sp, -0x60"), Err(UNKNOWN));
        for (mnemonic, operands) in [
            ("addi", "sp, sp, 0x80"),
            ("addi", "a0, sp, 0x8"),
            ("sw", "sp, 0x4(a0)"),
            ("sw", "ra, 0x7c(sp)"),
            ("lw", "ra, 0x7c(sp)"),
            ("beqz", "sp, 0x80000170"),
            ("mv", "a1, sp"),
            ("ret", ""),
        ] {
            assert_eq!(lowers(mnemonic, operands), Ok(0), "{mnemonic} {operands}");
        }
    }

    #[test]
    fn riscv_instructions_that_the_check_cannot_follow_are_refused() {
        let lowers = |mnemonic, operands| riscv(mnemonic, operands, false);
        for (mnemonic, operands) in [
            ("jr", "a0"),
            ("jalr", "s4"),
            ("c.jr", "a4"),
            ("c.jalr", "s4"),
        ] {
            assert_eq!(
                lowers(mnemonic, operands),
                Err(COMPUTED),
                "{mnemonic} {operands}"
            );
        }
        for (mnemonic, operands) in [
            ("sub", "sp, sp, a0"),
            ("mv", "sp, s0"),
            ("lw", "sp, 0x4(sp)"),
            ("csrrw", "sp, mscratch, sp"),
            ("auipc", "sp, 0x400"),
            ("addi", "sp, s0, -0x10"),
        ] {
            assert_eq!(
                lowers(mnemonic, operands),
                Err(UNKNOWN),
                "{mnemonic} {operands}"
            );
        }
        // The second half of a call that the disassembler names.
        assert_eq!(riscv("jalr", "-0x69c(ra)", true), Ok(0));
        assert_eq!(riscv("jr", "0x8(t1)", true), Ok(0));
    }

    #[test]
    fn the_lines_of_a_disassembly_are_told_apart() {
        assert_eq!(header("00000224 <dertos_svcall>:"), Some("dertos_svcall"));
        assert_eq!(
            header("80002038 <<board::Qemu as kernel::Board>::halt>:"),
            Some("<board::Qemu as kernel::Board>::halt")
        );
        assert_eq!(header("Disassembly of section .text:"), None);
        assert_eq!(
            instruction("     256:      \tmsr\tpsp, r1"),
            Some(("msr", "psp, r1"))
        );
        assert_eq!(instruction("80000166:      \tmret"), Some(("mret", "")));
        assert_eq!(
            instruction("target/ipc:\tfile format elf32-littlearm"),
            None
        );
        assert_eq!(instruction("Disassembly of section .text:"), None);
        assert_eq!(instruction(""), None);
        assert_eq!(
            target("0x1e00 <board::stop>     @ imm = #0x3c2"),
            Some("board::stop")
        );
        assert_eq!(
            target("-0xa2(ra) <<Qemu as Board>::halt+0x1c>"),
            Some("<Qemu as Board>::halt")
        );
        assert_eq!(
            target("r0, [pc, #0x44]         @ 0x208 <dertos_idle+0x4>"),
            Some("dertos_idle")
        );
        assert_eq!(target("sp, sp, #0x10"), None);
    }

    /// A kernel of three functions, as the disassembler prints one.
    const LISTING: &str = "
image:\tfile format elf32-littlearm

Disassembly of section .text:

00000100 <dertos_init>:
     100:      \tpush\t{r7, lr}
     102:      \tbl\t0x200 <helper>     @ imm = #0xfa
     106:      \tpop\t{r7, pc}

00000110 <dertos_trap>:
     110:      \tpush\t{r4, r5, r7, lr}
     112:      \tsub\tsp, #0x20
     114:      \tbl\t0x200 <helper>     @ imm = #0xe8
     118:      \tcbz\tr0, 0x11e <dertos_trap+0xe> @ imm = #0x2
     11a:      \tbl\t0x300 <deep>     @ imm = #0x1e2
     11e:      \tadd\tsp, #0x20
     120:      \tpop\t{r4, r5, r7, pc}

00000200 <helper>:
     200:      \tsub\tsp, #0x8
     202:      \tadd\tsp, #0x8
     204:      \tbx\tlr

00000300 <deep>:
     300:      \tpush\t{r4, lr}
     302:      \tsub\tsp, #0x100
     304:      \tadd\tsp, #0x100
     306:      \tpop\t{r4, pc}
";

    #[test]
    fn the_bound_is_the_deepest_chain_and_what_lies_around_it() {
        let functions = functions(Arch::CortexM, LISTING).unwrap();
        assert_eq!(functions["dertos_trap"].frame, 48);
        assert_eq!(
            functions["dertos_trap"].reaches,
            ["deep", "helper"].map(str::to_owned).into()
        );
        let (start, trap, chain) = bound(Arch::CortexM, LISTING).unwrap();
        // Each: its own frame, the deepest function below it, and what a
        // failure adds; for the trap, also what lies on the stack before.
        assert_eq!(start, 8 + 8 + 2 * 36);
        assert_eq!(trap, 48 + 264 + (36 + 40) + 2 * 36);
        assert_eq!(chain, ["dertos_trap", "deep"]);
    }

    #[test]
    fn the_start_counts_when_it_goes_deeper_than_a_trap() {
        let listing = LISTING.replace("0x200 <helper>     @ imm = #0xfa", "0x300 <deep>");
        let listing = listing.replace("\tbl\t0x300 <deep>     @ imm = #0x1e2\n", "\tnop\n");
        let (start, trap, chain) = bound(Arch::CortexM, &listing).unwrap();
        assert_eq!(start, 8 + 264 + 2 * 36);
        assert_eq!(trap, 48 + 8 + (36 + 40) + 2 * 36);
        assert_eq!(chain, ["dertos_init", "deep"]);
    }

    #[test]
    fn a_chain_without_an_end_has_no_bound() {
        let listing = LISTING.replace("\tsub\tsp, #0x8\n", "\tbl\t0x110 <dertos_trap>\n");
        let problem = bound(Arch::CortexM, &listing).unwrap_err();
        assert!(problem.contains("calls itself"), "{problem}");
    }

    #[test]
    fn an_instruction_that_cannot_be_followed_counts_only_where_the_kernel_reaches_it() {
        let computed = LISTING.replace("\tsub\tsp, #0x100\n", "\tblx\tr12\n");
        let problem = bound(Arch::CortexM, &computed).unwrap_err();
        assert_eq!(problem, format!("`blx r12` in deep {COMPUTED}"));
        // The same in a function that neither entry reaches: the reset
        // code, which sets the stack pointer.
        let apart = format!("{computed}\n00000400 <dertos_reset>:\n     400:\tmov\tsp, r0\n");
        let apart = apart.replace("<deep>     @ imm = #0x1e2", "<helper>");
        assert!(bound(Arch::CortexM, &apart).is_ok());
    }

    #[test]
    fn where_a_first_stage_leaves_for_the_kernel_its_stack_ends() {
        let leaves = "\n00000400 <left>:\n     400:\tmov\tsp, r1\n     402:\tbx\tr1\n";
        let listing = format!("{LISTING}{leaves}").replace("<helper>     @ imm = #0xfa", "<left>");
        let problem = bound(Arch::CortexM, &listing).unwrap_err();
        assert_eq!(problem, format!("`mov sp, r1` in left {UNKNOWN}"));
        let (start, ..) = bound(Arch::CortexM, &listing.replace("left", ENTER)).unwrap();
        assert_eq!(start, 8 + 2 * 36);
    }

    #[test]
    fn an_image_without_the_entries_of_a_kernel_has_no_bound() {
        let problem = bound(Arch::CortexM, &LISTING.replace("dertos_init", "other")).unwrap_err();
        assert_eq!(problem, "the image has no dertos_init");
    }

    #[test]
    fn a_symbol_is_found_by_its_whole_name() {
        let symbols = "20000508 B __ebss\n203fec00 A __stack_top\n00000000 T __stack_top_not\n";
        assert_eq!(address(symbols, "__stack_top").unwrap(), 0x203f_ec00);
        assert_eq!(address(symbols, "__ebss").unwrap(), 0x2000_0508);
        assert!(address(symbols, "__sbss").is_err());
    }
}
