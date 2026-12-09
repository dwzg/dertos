//! The tests of the `core` library, run for the three targets (ADR 0031,
//! step 2).
//!
//! The targets have no operating system, and the tests need one: a
//! harness, a heap, a way to print. So each target gets a twin: the
//! compiler's own description of the target, with Linux and the C library
//! musl added and nothing changed that decides which instructions are
//! made. The compiler that was built from source builds the libraries and
//! the tests for the twin, and the user mode of QEMU runs them, each test
//! in a process of its own, because a test that fails stops the program
//! as it does on a device. What this shows, and what the twins leave
//! open, is in `docs/verification/compiler.md`.

use crate::compiler::SETTINGS;
use crate::{BOARDS, each, files, jobs, path_str, root, run, run_with};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The emulator, in the version that runs the boards, and the C library:
/// where each is published, the name it unpacks to, and its SHA-256.
const QEMU: (&str, &str, &str) = (
    "https://download.qemu.org/qemu-11.1.4.tar.xz",
    "qemu-11.1.4",
    "2ec793f6eb71425797906837e05f7539df2ba580810d5bcfcbb06f2dc9b07458",
);
const MUSL: (&str, &str, &str) = (
    "https://musl.libc.org/releases/musl-1.2.5.tar.gz",
    "musl-1.2.5",
    "a9a118bbe84d8764da0ea0d28b3ab3fae8477fc7e4085d90102b8596fc7c75e4",
);

/// A target's twin: what LLVM is told in place of the bare-metal name,
/// the C library's name for the architecture and how its code is
/// compiled, and the emulator with the processor that it emulates.
struct Twin {
    target: &'static str,
    llvm: &'static str,
    libc: &'static str,
    c: &'static [&'static str],
    emulator: &'static [&'static str],
}

/// The C library for the two Arm twins is ARMv7-A code in Thumb state, and
/// the emulated processor is an A-profile one: Linux keeps a pointer for
/// each thread in a register that an M-profile processor does not have.
/// The code under test is the M-profile code that the compiler makes for
/// the target, which an A-profile processor runs as it is.
const ARM_C: &[&str] = &[
    "--target=armv7a-unknown-linux-musleabi",
    "-march=armv7-a",
    "-mthumb",
    "-mfloat-abi=soft",
];
const ARM_EMULATOR: &[&str] = &["qemu-arm", "-cpu", "max"];

const TWINS: &[Twin] = &[
    Twin {
        target: "thumbv8m.main-none-eabi",
        llvm: "thumbv8m.main-unknown-linux-musleabi",
        libc: "arm",
        c: ARM_C,
        emulator: ARM_EMULATOR,
    },
    Twin {
        target: "thumbv7em-none-eabi",
        llvm: "thumbv7em-unknown-linux-musleabi",
        libc: "arm",
        c: ARM_C,
        emulator: ARM_EMULATOR,
    },
    // The emulated processor has the instructions of RV32IMAC and no
    // others: an instruction outside them would stop the test.
    Twin {
        target: "riscv32imac-unknown-none-elf",
        llvm: "riscv32-unknown-linux-musl",
        libc: "riscv32",
        c: &[
            "--target=riscv32-unknown-linux-musl",
            "-march=rv32imac",
            "-mabi=ilp32",
        ],
        emulator: &["qemu-riscv32", "-cpu", "rv32i,m=true,a=true,c=true"],
    },
];

/// How the harness is told to run one test and nothing else, and how the
/// program ends when that test passed (`library/test` of the compiler).
const INVOKE: &str = "__RUST_TEST_INVOKE";
const PASSED: i32 = 50;

/// The two ways the tests are built: as DeRTOS is built, and as a release
/// build is by default, which is how the `core` that the compiler comes
/// with was built.
const WAYS: &[(&str, bool)] = &[("ours", true), ("plain", false)];

/// The fault of the code generator that the tests found.
const HOISTED: &str = "a fault of the code generator for RISC-V (LLVM 23.1.5): a \
                       multiplication wider than 32 bits by a constant that the pass \
                       \"constant hoisting\" has moved out of its place gives a wrong \
                       product. This test has such a multiplication when it is built at \
                       the default level; every build of DeRTOS is searched for one \
                       (`cargo xtask hoisted`)";

/// The failures that are known: the way of building, the target, the test,
/// and why it does not concern the code that DeRTOS ships.
const EXPLAINED: &[(&str, &str, &str, &str)] = &[(
    "plain",
    "riscv32imac-unknown-none-elf",
    "num::dec2flt::lemire::compute_float_f64_rounding",
    HOISTED,
)];

/// Runs `program` and gives how it ended and everything that it printed.
fn said(
    dir: &Path,
    program: &Path,
    args: &[&str],
    env: &[(&str, &str)],
) -> crate::Result<(Option<i32>, String)> {
    let output = Command::new(program)
        .args(args)
        .envs(env.iter().copied())
        .current_dir(dir)
        .output()
        .map_err(|error| format!("cannot run {}: {error}", program.display()))?;
    let mut printed = String::from_utf8_lossy(&output.stdout).into_owned();
    printed.push_str(&String::from_utf8_lossy(&output.stderr));
    Ok((output.status.code(), printed))
}

/// Fetches the archive of `what` into `dir`, compares its SHA-256, unpacks
/// it, and gives the directory that it unpacked to.
fn fetched(dir: &Path, what: (&str, &str, &str)) -> crate::Result<PathBuf> {
    let (url, name, sum) = what;
    let archive = url.rsplit('/').next().unwrap_or_default();
    if !dir.join(archive).exists() {
        run(dir, "curl", &["-sSfLO", url])?;
    }
    let (_, is) = said(dir, Path::new("sha256sum"), &[archive], &[])?;
    if !is.starts_with(sum) {
        return Err(format!("{archive} is not the file with SHA-256 {sum}").into());
    }
    if !dir.join(name).exists() {
        run(dir, "tar", &["xf", archive])?;
    }
    Ok(dir.join(name))
}

/// Builds the user mode of the emulator for the two architectures, once,
/// and gives the directory of the programs.
fn emulators(dir: &Path) -> crate::Result<PathBuf> {
    let (installed, build) = (dir.join("qemu"), dir.join("build-qemu"));
    if !installed.join("bin/qemu-riscv32").exists() {
        let source = fetched(dir, QEMU)?;
        fs::create_dir_all(&build)?;
        let configure = source.join("configure");
        let prefix = format!("--prefix={}", path_str(&installed)?);
        let lists = "--target-list=arm-linux-user,riscv32-linux-user";
        let args = [&prefix, lists, "--disable-docs", "--disable-werror"];
        run(&build, path_str(&configure)?, &args)?;
        run(&build, "make", &["-j", &jobs().to_string()])?;
        run(&build, "make", &["install"])?;
    }
    Ok(installed.join("bin"))
}

/// Builds the C library for a twin, and the library that the compiler's
/// libraries look into the stack with, from the compiler's own source;
/// once. Gives the directory of the libraries.
fn libraries(dir: &Path, compiler: &Path, twin: &Twin) -> crate::Result<PathBuf> {
    let installed = dir.join(format!("musl-{}", twin.libc));
    let lib = installed.join("lib");
    if lib.join("libunwind.a").exists() {
        return Ok(lib);
    }
    let source = fetched(dir, MUSL)?;
    let build = dir.join(format!("build-musl-{}", twin.libc));
    fs::create_dir_all(&build)?;
    let cc = format!("clang {}", twin.c.join(" "));
    let tools = [
        ("CC", cc.as_str()),
        ("AR", "llvm-ar"),
        ("RANLIB", "llvm-ranlib"),
        ("LIBCC", " "),
    ];
    let configure = source.join("configure");
    let prefix = format!("--prefix={}", path_str(&installed)?);
    let target = format!("--target={}", twin.libc);
    run_with(
        &build,
        path_str(&configure)?,
        &[&target, &prefix, "--disable-shared"],
        &tools,
    )?;
    run(&build, "make", &["-j", &jobs().to_string()])?;
    run(&build, "make", &["install"])?;

    let unwind = compiler.join("src/llvm-project/libunwind");
    let mut sources = Vec::new();
    files(&unwind.join("src"), &[".c", ".S", ".cpp"], &mut sources)?;
    // One file is for another system and does not compile for this one.
    sources.retain(|file| !file.ends_with("UnwindRustSgx.c"));
    let include = format!("-I{}", path_str(&unwind.join("include"))?);
    let headers = installed.join("include");
    let mut objects = Vec::new();
    for file in &sources {
        let name = file
            .file_name()
            .and_then(|name| name.to_str())
            .unwrap_or_default();
        let object = format!("{name}.o");
        let cxx = name.ends_with(".cpp");
        let mut args = twin.c.to_vec();
        args.extend(["-nostdlibinc", "-isystem", path_str(&headers)?, &include]);
        args.extend([
            "-Os",
            "-DNDEBUG",
            "-D_LIBUNWIND_IS_NATIVE_ONLY",
            "-funwind-tables",
        ]);
        args.extend(["-D_LIBUNWIND_HIDE_SYMBOLS", "-fvisibility=hidden"]);
        if cxx {
            args.extend(["-std=c++17", "-nostdinc++", "-fno-exceptions", "-fno-rtti"]);
        } else {
            args.push("-std=c99");
        }
        args.extend(["-c", path_str(file)?, "-o", &object]);
        run(&build, if cxx { "clang++" } else { "clang" }, &args)?;
        objects.push(object);
    }
    let archive = lib.join("libunwind.a");
    let mut args = vec!["rcs", path_str(&archive)?];
    args.extend(objects.iter().map(String::as_str));
    run(&build, "llvm-ar", &args)?;
    Ok(lib)
}

/// The description of a twin: every field of the compiler's description
/// of the target but its name for LLVM, then Linux, the C library, and the
/// files that a program for them starts and ends with.
fn description(rustc: &Path, twin: &Twin, lib: &Path) -> crate::Result<String> {
    let args = [
        "-Zunstable-options",
        "--print",
        "target-spec-json",
        "--target",
        twin.target,
    ];
    let (code, is) = said(&root(), rustc, &args, &[("RUSTC_BOOTSTRAP", "1")])?;
    if code != Some(0) {
        return Err(format!("the compiler does not describe {}: {is}", twin.target).into());
    }
    let (mut text, mut inside) = (String::from("{\n"), false);
    for line in is.lines() {
        let field = line.trim_start();
        // What the target is called and how well it is supported: several lines.
        inside |= field.starts_with("\"metadata\"");
        if inside {
            inside = !field.starts_with('}');
        } else if line.ends_with(['{', '[']) && line != "{" {
            return Err(format!("{}: a field over several lines: {line}", twin.target).into());
        } else if !["{", "}", "\"llvm-target\"", "\"crt-objects-fallback\""]
            .iter()
            .any(|left_out| field.starts_with(left_out))
        {
            writeln!(text, "{},", line.trim_end_matches(','))?;
        }
    }
    let file = |name: &str| lib.join(name).display().to_string();
    write!(
        text,
        "  \"crt-static-default\": true,\n  \"crt-static-respected\": true,\n  \"env\": \
         \"musl\",\n  \"has-thread-local\": true,\n  \"llvm-target\": \"{}\",\n  \"os\": \
         \"linux\",\n  \"pre-link-objects\": {{\"static-nopic-exe\": [\"{}\", \"{}\"]}},\n  \
         \"post-link-objects\": {{\"static-nopic-exe\": [\"{}\"]}},\n  \"target-family\": \
         [\"unix\"]\n}}\n",
        twin.llvm,
        file("crt1.o"),
        file("crti.o"),
        file("crtn.o"),
    )?;
    Ok(text)
}

/// The names that the test program at `args` lists, with `more` said to it.
fn listed(emulator: &Path, args: &[&str], more: &[&str]) -> crate::Result<Vec<String>> {
    let (_, printed) = said(&root(), emulator, &[args, &["--list"], more].concat(), &[])?;
    let names = printed
        .lines()
        .filter_map(|line| line.strip_suffix(": test"));
    Ok(names.map(str::to_owned).collect())
}

/// Builds and runs the tests of `core` for every twin, both ways, and adds
/// the counts to `report`, each failure that is explained to `reasons` and
/// each that is not to `problems`.
pub fn check(
    source: &Path,
    host: &str,
    out: &Path,
    report: &mut String,
    reasons: &mut BTreeMap<&'static str, Vec<String>>,
    problems: &mut Vec<String>,
) -> crate::Result {
    let dir = crate::tools_dir().join("twins");
    fs::create_dir_all(&dir)?;
    let emulators = emulators(&dir)?;
    let rustc = source.join("build").join(host).join("stage1/bin/rustc");
    let cargo = source.join("build").join(host).join("stage0/bin/cargo");
    report.push_str(
        "\n## core: the tests of the `core` library, for a Linux twin of each target, under \
         the emulator\n\n| Target | Built | Tests | Left out | Passed | Failed |\n\
         |---|---|---|---|---|---|\n",
    );
    for board in BOARDS {
        let twin = TWINS.iter().find(|twin| twin.target == board.target);
        let twin = twin.ok_or_else(|| format!("{} has no twin", board.target))?;
        let lib = libraries(&dir, source, twin)?;
        let spec = dir.join(format!("{}-twin.json", twin.target));
        fs::write(&spec, description(&rustc, twin, &lib)?)?;
        let emulator = emulators.join(twin.emulator.first().copied().unwrap_or_default());
        for (way, ours) in WAYS {
            // The C library is the one that the `libc` crate's newer
            // description is of; a test that fails stops the program.
            let mut flags = format!(
                "-L native={} --cfg libc_unstable_musl_v1_2_3 -Zpanic-abort-tests",
                path_str(&lib)?
            );
            if *ours {
                write!(flags, " {}", SETTINGS.join(" "))?;
            }
            let env = [
                ("RUSTC", path_str(&rustc)?),
                ("RUSTC_BOOTSTRAP", "1"),
                ("RUSTFLAGS", flags.as_str()),
            ];
            let target_dir = dir.join(format!("target-{way}"));
            let jobs = jobs().to_string();
            let args = [
                "test",
                "--no-run",
                "--release",
                "-p",
                "coretests",
                "-j",
                &jobs,
                "-Zbuild-std=std,panic_abort,test",
                "-Zjson-target-spec",
                "--target",
                path_str(&spec)?,
                "--target-dir",
                path_str(&target_dir)?,
            ];
            println!("$ cargo {}", args.join(" "));
            let (code, printed) = said(&source.join("library"), &cargo, &args, &env)?;
            fs::write(
                out.join(format!("core-{}-{way}.log", twin.target)),
                &printed,
            )?;
            let program = printed.lines().find_map(|line| {
                let (_, path) = line.split_once("Executable tests/lib.rs (")?;
                path.strip_suffix(')')
            });
            let (Some(0), Some(program)) = (code, program) else {
                problems.push(format!(
                    "core, {}, {way}: the tests are not built",
                    twin.target
                ));
                continue;
            };
            let run: Vec<&str> = twin
                .emulator
                .iter()
                .skip(1)
                .copied()
                .chain([program])
                .collect();
            let all = listed(&emulator, &run, &[])?;
            let left_out = listed(&emulator, &run, &["--ignored"])?;
            let tests: Vec<_> = all.iter().filter(|test| !left_out.contains(test)).collect();
            let failed = each(&tests, |_, test| {
                let (code, printed) = said(&root(), &emulator, &run, &[(INVOKE, test.as_str())])?;
                Ok((code != Some(PASSED)).then(|| ((*test).clone(), printed)))
            })?;
            let failed: Vec<_> = failed.into_iter().flatten().collect();
            writeln!(
                report,
                "| {} | {way} | {} | {} | {} | {} |",
                twin.target,
                all.len(),
                left_out.len(),
                tests.len().saturating_sub(failed.len()),
                failed.len(),
            )?;
            if tests.is_empty() {
                problems.push(format!("core, {}, {way}: no test ran", twin.target));
            }
            for (test, printed) in failed {
                let name = format!("core, {}, {way}: {test}", twin.target);
                let known = EXPLAINED.iter().find(|(of, target, known, _)| {
                    of == way && *target == twin.target && *known == test
                });
                match known {
                    Some((.., reason)) => reasons.entry(reason).or_default().push(name),
                    None => {
                        println!("{name}\n{printed}");
                        problems.push(format!("{name} fails, and nothing explains it"));
                    }
                }
            }
        }
    }
    Ok(())
}
