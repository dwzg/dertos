//! The compiler's own tests, run by this project for its targets and with
//! its settings (ADR 0031, step 2).
//!
//! The compiler is built from the source of the pinned version, and its
//! test suites are run three times: as they are for the machine that
//! builds; the suites that only compile, for the three targets; and the
//! tests of the language with the settings that DeRTOS is built with.
//! Then the tests of the `core` library are run for the targets
//! (`twins.rs`). Every test that fails must be one that is explained here
//! or there, or the command fails. What it says about the compiler, and what it does not,
//! is in `docs/verification/compiler.md`.

use crate::{BOARDS, capture, root, tools_dir, twins};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs::{self, File};
use std::path::Path;
use std::process::Command;

/// Where the releases of the compiler's source are published.
const DIST: &str = "https://static.rust-lang.org/dist";

/// The suites that compile a program and look at what the compiler made
/// of it, without running it.
const COMPILED: &[&str] = &["tests/codegen-llvm", "tests/assembly-llvm", "tests/mir-opt"];

/// The suite about the language: programs that must be refused or
/// accepted, and several thousand that are run.
const LANGUAGE: &str = "tests/ui";

/// The settings of the build (`SETTINGS` in `assurance.rs`) that a test of
/// the language can be compiled with. Not among them: optimisation of the
/// whole program at link time, which a test with a library of its own
/// does not take.
pub const SETTINGS: &[&str] = &[
    "-Copt-level=s",
    "-Ccodegen-units=1",
    "-Coverflow-checks=on",
    "-Cjump-tables=no",
];

/// What a failing test prints when it needs the standard library, which
/// the three targets do not have.
const NEEDS_STD: &str = "can't find crate for `std`";

/// Why the classes of failures do not show a fault of the compiler.
const WRAPS: &str = "expects arithmetic to wrap; with the checks for overflow that DeRTOS \
                     builds with, the overflow is refused or stops the program, as it must";
const MESSAGES: &str = "expects the messages of a build without optimisation; the optimised \
                        build reports the fault at another place, or does not build the \
                        unused code that has it";
const PRINTED: &str = "compares sizes of types or a list of calls, which optimisation changes";
const BROKEN: &str = "gives the compiler intermediate code that is broken on purpose; the \
                      optimised build refuses it at an earlier step than the test expects";

/// The failures that are known, each with its reason: the run, the
/// beginning of the name of the test, and why it does not concern the code
/// that DeRTOS ships. Reasons are from reading what each failing test
/// printed.
const EXPLAINED: &[(&str, &str, &str)] = &[
    (
        "targets",
        "tests/codegen-llvm/gdb_debug_script_load.rs",
        "expects a section of scripts for a debugger, which these targets are defined not to \
         get (`emit_debug_gdb_scripts: false`)",
    ),
    (
        "targets",
        "tests/codegen-llvm/inlining-target-feature-differences.rs",
        "expects the text `define noundef`, where these targets write `define dso_local \
         noundef`; the function is inlined, which is what the test is about",
    ),
    (
        "settings",
        "tests/ui/iterators/iter-step-overflow-ndebug.rs",
        WRAPS,
    ),
    (
        "settings",
        "tests/ui/iterators/iter-sum-overflow-ndebug.rs",
        WRAPS,
    ),
    (
        "settings",
        "tests/ui/iterators/rangefrom-overflow-ndebug.rs",
        WRAPS,
    ),
    (
        "settings",
        "tests/ui/numbers-arithmetic/next-power-of-two-overflow-ndebug.rs",
        WRAPS,
    ),
    (
        "settings",
        "tests/ui/consts/const-int-arithmetic-overflow.rs",
        WRAPS,
    ),
    (
        "settings",
        "tests/ui/codegen/equal-pointers-unequal/",
        "shows a known fault of the compiler with the addresses of variables that no longer \
         exist (rust-lang/rust#107975) and subtracts two such addresses; with the checks for \
         overflow the subtraction stops the program first. The core takes no address as a \
         number",
    ),
    (
        "settings",
        "tests/ui/codegen/overflow-during-mono.rs",
        MESSAGES,
    ),
    (
        "settings",
        "tests/ui/codegen/normalization-overflow/recursion-issue-131342.rs",
        MESSAGES,
    ),
    (
        "settings",
        "tests/ui/consts/const-eval/issue-50814.rs",
        MESSAGES,
    ),
    (
        "settings",
        "tests/ui/consts/mono-reachable-invalid-const.rs",
        MESSAGES,
    ),
    (
        "settings",
        "tests/ui/inline-const/const-expr-generic-err.rs",
        MESSAGES,
    ),
    (
        "settings",
        "tests/ui/intrinsics/bad-intrinsic-monomorphization.rs",
        MESSAGES,
    ),
    (
        "settings",
        "tests/ui/intrinsics/non-integer-atomic.rs",
        MESSAGES,
    ),
    (
        "settings",
        "tests/ui/layout/size-of-val-raw-too-big-64.rs",
        MESSAGES,
    ),
    (
        "settings",
        "tests/ui/layout/too-big-with-padding.rs",
        MESSAGES,
    ),
    ("settings", "tests/ui/limits/vtable.rs", MESSAGES),
    ("settings", "tests/ui/lint/issue-117949.rs", MESSAGES),
    (
        "settings",
        "tests/ui/lint/lint-overflowing-ops.rs",
        MESSAGES,
    ),
    ("settings", "tests/ui/lint/large_assignments/", MESSAGES),
    (
        "settings",
        "tests/ui/structs/default-field-values/post-mono.rs",
        MESSAGES,
    ),
    ("settings", "tests/ui/asm/inline-syntax.rs#arm", MESSAGES),
    ("settings", "tests/ui/force-inlining/asm.rs", MESSAGES),
    ("settings", "tests/ui/async-await/future-sizes/", PRINTED),
    ("settings", "tests/ui/print_type_sizes/async.rs", PRINTED),
    (
        "settings",
        "tests/ui/panics/short-ice-remove-middle-frames",
        PRINTED,
    ),
    (
        "settings",
        "tests/ui/mir/lint/assignment-overlap.rs",
        BROKEN,
    ),
    (
        "settings",
        "tests/ui/mir/validate/project-into-simd.rs",
        BROKEN,
    ),
    (
        "settings",
        "tests/ui/linkage-attr/linkage1.rs",
        "a weak reference into a library that is linked when the program starts, an unstable \
         feature that DeRTOS does not use; the reference is empty in the optimised build. \
         Our reading, not looked into: the call that keeps the library linked is inlined",
    ),
];

/// One suite run for one target: how many tests passed, failed and were
/// left out.
struct Counts {
    suite: String,
    target: String,
    passed: String,
    failed: String,
    ignored: String,
}

/// What a run of the test driver printed, taken apart: the counts of every
/// suite, and every failing test with what it printed.
fn results(log: &str) -> (Vec<Counts>, Vec<(String, String)>) {
    let (mut counts, mut failures) = (Vec::new(), Vec::new());
    let mut suite = (String::new(), String::new());
    let mut failing: Option<(String, String)> = None;
    for line in log.lines() {
        if let Some(rest) = line.strip_prefix("Testing stage2 with compiletest suite=") {
            let name = rest.split(' ').next().unwrap_or_default();
            let target = rest.rsplit('(').next().unwrap_or_default();
            suite = (name.to_owned(), target.trim_end_matches(')').to_owned());
        } else if let Some(rest) = line.strip_prefix("test result: ") {
            let number = |of: &str| {
                let before = rest.split(of).next().unwrap_or_default();
                before.rsplit(' ').nth(1).unwrap_or("?").to_owned()
            };
            counts.push(Counts {
                suite: suite.0.clone(),
                target: suite.1.clone(),
                passed: number("passed"),
                failed: number("failed"),
                ignored: number("ignored"),
            });
        } else if let Some(name) = line.strip_suffix(" stdout ----") {
            let name = name.rsplit(' ').next().unwrap_or_default();
            failing = Some((format!("{name} ({})", suite.1), String::new()));
        } else if line.ends_with(" stdout end ----") {
            failures.extend(failing.take());
        } else if let Some((_, printed)) = &mut failing {
            printed.push_str(line);
            printed.push('\n');
        }
    }
    (counts, failures)
}

/// The pinned compiler: its version and the commit it was built from.
fn pinned() -> crate::Result<(String, String)> {
    let said = capture(&root(), "rustc", &["-vV"])?;
    let field = |name: &str| {
        let line = said.lines().find_map(|line| line.strip_prefix(name));
        line.map(|value| value.trim().to_owned())
            .ok_or_else(|| format!("rustc does not say its {name}"))
    };
    Ok((field("release:")?, field("commit-hash:")?))
}

/// Runs `program` in `dir` with everything it prints going to the file
/// `log`, and gives what it printed. That it fails is no error here: a
/// suite with a failing test fails.
fn logged(dir: &Path, program: &str, args: &[&str], log: &Path) -> crate::Result<String> {
    println!("$ {program} {}", args.join(" "));
    let file = File::create(log)?;
    Command::new(program)
        .args(args)
        .current_dir(dir)
        .stdout(file.try_clone()?)
        .stderr(file)
        .status()
        .map_err(|error| format!("cannot run {program}: {error}"))?;
    Ok(fs::read_to_string(log)?)
}

/// Builds the pinned compiler from its source, runs its tests, and writes
/// `target/compiler-tests/report.md`: the counts of every suite and every
/// failing test with its reason. Fails if a test fails without a reason
/// here, or if a suite did not run.
pub fn check() -> crate::Result {
    if !cfg!(target_os = "linux") {
        return Err(
            "the tests of `core` run under the emulator's user mode, which is for \
                    Linux only"
                .into(),
        );
    }
    let (version, commit) = pinned()?;
    let dir = tools_dir().join("rustc-src");
    let name = format!("rustc-{version}-src");
    let source = dir.join(&name);
    fs::create_dir_all(&dir)?;
    if !source.exists() {
        let archive = format!("{name}.tar.xz");
        crate::run(&dir, "curl", &["-sSfLO", &format!("{DIST}/{archive}")])?;
        crate::run(&dir, "tar", &["xf", &archive])?;
    }
    // The source is the one that the compiler in use was built from.
    let built_from = fs::read_to_string(source.join("git-commit-hash"))?;
    if built_from.trim() != commit {
        return Err(format!("{} is not the source of commit {commit}", source.display()).into());
    }

    let host = capture(&root(), "rustc", &["-vV"])?;
    let host = host.lines().find_map(|line| line.strip_prefix("host: "));
    let host = host.ok_or("rustc does not say its host")?.to_owned();
    let mut targets: Vec<&str> = BOARDS.iter().map(|board| board.target).collect();
    targets.dedup();
    let mut settings = format!(
        "change-id = \"ignore\"\n\n[llvm]\ndownload-ci-llvm = false\ntargets = \
         \"X86;ARM;RISCV\"\nexperimental-targets = \"\"\n\n[build]\ntarget = \
         [\"{host}\", \"{}\"]\ndocs = false\nextended = false\n\n[rust]\nchannel = \
         \"stable\"\nlld = true\n",
        targets.join("\", \"")
    );
    // A C compiler for the targets: only clang is one for all of them.
    for target in &targets {
        write!(
            settings,
            "\n[target.\"{target}\"]\ncc = \"clang\"\ncxx = \"clang++\"\nar = \"llvm-ar\"\n"
        )?;
    }
    fs::write(source.join("bootstrap.toml"), settings)?;

    let out = root().join("target/compiler-tests");
    fs::create_dir_all(&out)?;
    let test = [
        "x.py",
        "test",
        "--stage",
        "2",
        "--no-fail-fast",
        "--force-rerun",
    ];
    let mut runs = Vec::new();

    let mut plain = test.to_vec();
    plain.extend(["--target", &host]);
    plain.extend(COMPILED);
    plain.push(LANGUAGE);
    runs.push((
        "host",
        "as the tests are, for the machine that builds",
        plain,
        4,
    ));

    let all = targets.join(",");
    let mut cross = test.to_vec();
    cross.extend(["--target", &all]);
    cross.extend(COMPILED);
    let suites = COMPILED.len().saturating_mul(targets.len());
    runs.push((
        "targets",
        "the suites that only compile, for the three targets",
        cross,
        suites,
    ));

    let flags: Vec<_> = SETTINGS
        .iter()
        .map(|flag| format!("--compiletest-rustc-args={flag}"))
        .collect();
    let mut ours = test.to_vec();
    ours.extend(["--target", &host, LANGUAGE]);
    ours.extend(flags.iter().map(String::as_str));
    runs.push((
        "settings",
        "the tests of the language, with the settings of the build",
        ours,
        1,
    ));

    let mut report = format!(
        "# The compiler's own tests\n\nrustc {version}, built from the source of commit \
         {commit}, on {host}.\n"
    );
    let mut reasons: BTreeMap<&str, Vec<String>> = BTreeMap::new();
    let mut problems = Vec::new();
    for (run, about, args, suites) in runs {
        let log = logged(
            &source,
            "python3",
            &args,
            &out.join(run).with_extension("log"),
        )?;
        let (counts, failures) = results(&log);
        if counts.len() != suites {
            problems.push(format!("{run}: {} of {suites} suites ran", counts.len()));
        }
        write!(report, "\n## {run}: {about}\n\n")?;
        report.push_str("| Suite | Target | Passed | Failed | Left out |\n|---|---|---|---|---|\n");
        for c in counts {
            let (suite, target) = (c.suite, c.target);
            let (passed, failed, ignored) = (c.passed, c.failed, c.ignored);
            writeln!(
                report,
                "| {suite} | {target} | {passed} | {failed} | {ignored} |"
            )?;
        }
        for (test, printed) in failures {
            let known = EXPLAINED
                .iter()
                .find(|(of, start, _)| *of == run && test.starts_with(start));
            let reason = match known {
                Some((_, _, reason)) => reason,
                None if run == "targets" && printed.contains(NEEDS_STD) => {
                    "needs the standard library, which the three targets do not have"
                }
                None => {
                    problems.push(format!("{run}: {test} fails, and nothing explains it"));
                    continue;
                }
            };
            reasons
                .entry(reason)
                .or_default()
                .push(format!("{run}: {test}"));
        }
    }
    twins::check(
        &source,
        &host,
        &out,
        &mut report,
        &mut reasons,
        &mut problems,
    )?;
    report.push_str("\n## Every failing test, by its reason\n");
    for (reason, tests) in reasons {
        write!(report, "\n### {} tests: {reason}\n\n", tests.len())?;
        for test in tests {
            writeln!(report, "- `{test}`")?;
        }
    }
    fs::write(out.join("report.md"), report)?;
    if problems.is_empty() {
        println!(
            "every failing test of the compiler is explained: target/compiler-tests/report.md"
        );
        Ok(())
    } else {
        Err(problems.join("\n       ").into())
    }
}
