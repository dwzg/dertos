//! Tasks contain no unsafe code (ADR 0014).
//!
//! Memory protection is what keeps a task in its own memory. That a task
//! is written without unsafe code is a second barrier before it: such a
//! task cannot even try. The check covers the programs of the tasks and
//! every library that they link. What needs unsafe code is listed here by
//! file, with the reason.
//!
//! A crate that forbids unsafe code can still expand a macro of another
//! crate that contains some, and the compiler does not object. So the
//! check also refuses the word itself, outside comments.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use crate::{Result, TASKS_CRATE, capture, root};

/// The packages whose binaries are tasks.
const TASK_PACKAGES: &[&str] = &[TASKS_CRATE];

/// The files that may contain unsafe code, and why.
const EXCEPTIONS: &[(&str, &str)] = &[
    (
        "crates/dertos-user/src/lib.rs",
        "the trap instruction of a system call, the start-up code, and the name under which the start-up code finds the task",
    ),
    (
        "boards/qemu/uart/src/lib.rs",
        "the registers of the UART, which a task that has it writes to",
    ),
    (
        "boards/qemu/update/src/lib.rs",
        "the words that a system leaves for the first stage, which a task that has them reads and writes",
    ),
    (
        "boards/qemu/update/src/flash.rs",
        "the registers of the device's flash and the flash itself, which the first stage writes",
    ),
    (
        "boards/qemu/i2c/src/lib.rs",
        "the registers of the I2C bus, which a task that has it writes to",
    ),
    (
        "boards/qemu/timer/src/lib.rs",
        "the registers of a timer, which a task that has it writes to",
    ),
    (
        "boards/qemu/watchdog/src/lib.rs",
        "the registers of the watchdog, which a task that has it writes to",
    ),
    (
        "boards/qemu/counter/src/lib.rs",
        "the registers of a timer, which a task that has it reads and writes",
    ),
    (
        "boards/qemu/supply/src/lib.rs",
        "the line of the supply monitor, which a task that has it raises",
    ),
    (
        "boards/qemu/keys/src/lib.rs",
        "the page of the device's key, which the task that has it reads",
    ),
    (
        "boards/qemu/ram/src/lib.rs",
        "the registers of the RAM's error correction and a word of the task's own, into which it plants wrong bits",
    ),
    (
        "boards/qemu/tasks/src/bin/schedule-background.rs",
        "test: puts a known value into every register",
    ),
    (
        "boards/qemu/tasks/src/bin/faults-tampers.rs",
        "test: writes to a register of the kernel's timer",
    ),
    (
        "boards/qemu/tasks/src/bin/faults-undefined.rs",
        "test: executes an instruction that does not exist",
    ),
    (
        "boards/qemu/tasks/src/bin/faults-returns.rs",
        "test: returns from a function that never returns",
    ),
    (
        "boards/qemu/tasks/src/bin/faults-strays.rs",
        "test: moves its stack pointer out of its stack",
    ),
    (
        "boards/qemu/tasks/src/bin/isolation-reads.rs",
        "test: reads memory of another task",
    ),
    (
        "boards/qemu/tasks/src/bin/isolation-writes.rs",
        "test: writes to memory of the kernel",
    ),
    (
        "boards/qemu/tasks/src/bin/isolation-executes.rs",
        "test: calls instructions on its stack",
    ),
    (
        "boards/qemu/tasks/src/bin/isolation-snoops.rs",
        "test: reads flash of the kernel",
    ),
];

const FORBID: &str = "#![forbid(unsafe_code)]";

/// Every source file of every task, and of every library that a task
/// links, is free of unsafe code or listed in [`EXCEPTIONS`]; and nothing
/// is listed that needs no exception.
pub fn check() -> Result {
    let mut files = BTreeSet::new();
    let mut problems = Vec::new();
    for package in TASK_PACKAGES {
        // One line for each package that ends up in a task, on any board:
        // its name, its version and, in brackets, where it is.
        let linked = ["--edges", "normal", "--target", "all", "--all-features"];
        let plain = ["--prefix", "none", "--format", "{p}"];
        let tree = [&["tree", "-p", package], &linked[..], &plain[..]].concat();
        for line in capture(&root(), "cargo", &tree)?.lines() {
            match line.split_once(" (/") {
                Some((_, rest)) => {
                    let dir = rest.split(')').next().unwrap_or_default();
                    sources(&Path::new("/").join(dir).join("src"), &mut files)?;
                }
                None => problems.push(format!("{line}: not a crate of this repository")),
            }
        }
    }

    let mut excepted = 0usize;
    for file in &files {
        let name = file.strip_prefix(root())?.display().to_string();
        let found = wrong(&fs::read_to_string(file)?, is_crate_root(file));
        let exception = EXCEPTIONS.iter().any(|(listed, _)| *listed == name);
        match (found, exception) {
            (Some(found), false) => problems.push(format!("{name}: {found}")),
            (None, true) => problems.push(format!("{name}: is listed but needs no exception")),
            (Some(_), true) => excepted = excepted.saturating_add(1),
            (None, false) => {}
        }
    }
    for (listed, _) in EXCEPTIONS {
        if !files.contains(&root().join(listed)) {
            problems.push(format!("{listed}: is listed but not part of any task"));
        }
    }

    if problems.is_empty() {
        let free = files.len().saturating_sub(excepted);
        println!("{free} files of tasks without unsafe code, {excepted} listed exceptions");
        Ok(())
    } else {
        Err(format!("unsafe code in tasks:\n  {}", problems.join("\n  ")).into())
    }
}

/// Adds the Rust source files below `dir`.
fn sources(dir: &Path, files: &mut BTreeSet<PathBuf>) -> Result {
    for entry in fs::read_dir(dir).map_err(|error| format!("{}: {error}", dir.display()))? {
        let path = entry?.path();
        if path.is_dir() {
            sources(&path, files)?;
        } else if path.extension().is_some_and(|extension| extension == "rs") {
            files.insert(path);
        }
    }
    Ok(())
}

/// Whether `file` is where a crate starts: a library, or a binary in one of
/// the places where cargo looks for them.
fn is_crate_root(file: &Path) -> bool {
    let name = file.file_name().unwrap_or_default();
    let parent = file.parent().unwrap_or(Path::new(""));
    let in_bin = |dir: &Path| dir.file_name().is_some_and(|name| name == "bin");
    let top = parent.file_name().is_some_and(|name| name == "src");
    (top && (name == "lib.rs" || name == "main.rs"))
        || in_bin(parent)
        || (name == "main.rs" && parent.parent().is_some_and(in_bin))
}

/// What is wrong with a source file of a task, if anything: a crate must
/// forbid unsafe code where it starts, and no file may contain the word.
fn wrong(source: &str, crate_root: bool) -> Option<&'static str> {
    // What follows `//` on a line is a comment, and the lint that the
    // crate forbids is not a use of the word.
    let code = source
        .lines()
        .map(|line| line.split("//").next().unwrap_or_default());
    let mut words = code.flat_map(|line| line.split(|c: char| !c.is_alphanumeric() && c != '_'));
    if words.any(|word| word == "unsafe") {
        Some("contains the word `unsafe`")
    } else if crate_root && !source.lines().any(|line| line == FORBID) {
        Some("does not forbid unsafe code")
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TASK: &str = "//! A task.\n#![no_std]\n#![forbid(unsafe_code)]\nfn main() {}\n";

    #[test]
    fn a_task_that_forbids_unsafe_code_and_has_none_is_in_order() {
        assert_eq!(wrong(TASK, true), None);
        // A file that is not where a crate starts has nothing to forbid.
        assert_eq!(wrong("fn helper() {}\n", false), None);
        // The word may be used in a comment, and as part of another word.
        let comment =
            "/// Needs no unsafe code.\nfn f() {} // unsafe? no\nfn unsafe_looking() {}\n";
        assert_eq!(wrong(comment, false), None);
    }

    #[test]
    fn a_task_that_does_not_forbid_unsafe_code_is_refused() {
        let missing = TASK.replace("#![forbid(unsafe_code)]\n", "");
        assert_eq!(wrong(&missing, true), Some("does not forbid unsafe code"));
        // Denying is not forbidding: an `allow` further down would undo it.
        let denied = TASK.replace("forbid", "deny");
        assert_eq!(wrong(&denied, true), Some("does not forbid unsafe code"));
        let commented = TASK.replace("#![forbid", "// #![forbid");
        assert_eq!(wrong(&commented, true), Some("does not forbid unsafe code"));
    }

    #[test]
    fn the_word_is_refused_wherever_it_is_code() {
        let found = Some("contains the word `unsafe`");
        for code in [
            "fn f() { unsafe { g() } }",
            "unsafe fn f() {}",
            "#[unsafe(no_mangle)]\nfn f() {}",
            "unsafe impl Sync for X {}",
            "#![allow(unsafe_code)]\nfn f() {unsafe{}}",
            // Unsafe code in a macro is not refused by the compiler where
            // the macro is used, even in a crate that forbids it.
            "macro_rules! peek { ($a:expr) => { unsafe { *$a } }; }",
        ] {
            assert_eq!(wrong(&format!("{TASK}{code}\n"), true), found, "{code}");
            assert_eq!(wrong(code, false), found, "{code}");
        }
    }

    #[test]
    fn crates_start_where_cargo_looks_for_them() {
        for root in [
            "a/src/lib.rs",
            "a/src/main.rs",
            "a/src/bin/t.rs",
            "a/src/bin/t/main.rs",
        ] {
            assert!(is_crate_root(Path::new(root)), "{root}");
        }
        for other in [
            "a/src/t.rs",
            "a/src/m/lib.rs",
            "a/src/bin/t/part.rs",
            "a/src/m/main.rs",
        ] {
            assert!(!is_crate_root(Path::new(other)), "{other}");
        }
    }
}
