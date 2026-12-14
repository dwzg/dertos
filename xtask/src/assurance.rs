//! Checks on the project itself rather than on its behaviour: what it
//! depends on, how large it is, whether it builds the same twice, and
//! whether the installed tools are the pinned ones.

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

use crate::{BOARDS, DEVICE_CRATES, EXTRACTED_DIR, FIRST, Result, SCENARIOS, VERIFIED_CRATE};
use crate::{
    EMIT, build_board, capture, images, llvm_tool, privileged, root, run, run_with, tools_dir,
};

/// The most flash (code and constant data) the kernel image of a scenario
/// or the first stage may take, in bytes. The limit catches a step change,
/// such as zeroed memory ending up in the image. The first stage takes
/// some 6 KiB, most of it SHA-256 and signatures. A kernel with tasks takes up to 12 KiB;
/// the self-test carries the reference model as well, which grows with the
/// core, and all of the core, of which a kernel has only what it calls:
/// 28 KiB with SHA-256 and signatures, and 10 KiB more for the tests of the
/// constructs of the language. A task has no budget here: it is
/// linked into the flash that its system describes, and does not link if
/// it is larger. So is the first stage, into 8 KiB.
fn flash_budget(program: &str) -> u64 {
    match program {
        "selftest" => 44 * 1024,
        FIRST => 7 * 1024,
        _ => 13 * 1024,
    }
}

/// The least share of lines that the host tests must execute, in percent,
/// in the crates that run on the development machine.
const LINE_COVERAGE: &str = "95";

/// Everything from the standard library that the generated Lean code of the
/// core may refer to. The fewer, the less the proofs rest on the model that
/// Aeneas has of the standard library. The functions of numbers are for
/// SHA-256, and Aeneas states each in one line: an addition or a rotation
/// of bit vectors.
const CORE_USES: &[&str] = &[
    "core.clone.Clone",
    "core.marker.Copy",
    "core.num.U32.rotate_right",
    "core.num.U32.wrapping_add",
    "core.num.U64.wrapping_add",
];

const TOOLS_FILE: &str = "docs/verification/tools.md";

/// Licences, security advisories and sources of every dependency
/// (`deny.toml`).
pub fn deny() -> Result {
    run(&root(), "cargo", &["deny", "check"])
}

/// The API documentation builds without warnings, so no link in it is
/// broken.
pub fn rustdoc() -> Result {
    let args = ["doc", "--no-deps", "--document-private-items"];
    run_with(&root(), "cargo", &args, &[("RUSTDOCFLAGS", "-D warnings")])
}

/// The core has no dependencies and uses next to nothing of the standard
/// library.
pub fn core_surface() -> Result {
    let manifest = fs::read_to_string(root().join(VERIFIED_CRATE).join("Cargo.toml"))?;
    let manifest: toml::Table = toml::from_str(&manifest)?;
    let dependencies = manifest
        .iter()
        .filter(|(section, _)| section.contains("dependencies"));
    if dependencies
        .into_iter()
        .any(|(_, list)| list.as_table().is_none_or(|list| !list.is_empty()))
    {
        return Err(format!("{VERIFIED_CRATE} must not have dependencies of any kind").into());
    }

    let mut used = BTreeSet::new();
    for entry in fs::read_dir(root().join(EXTRACTED_DIR))? {
        let lean = fs::read_to_string(entry?.path())?;
        let words = lean.split(|c: char| !(c.is_alphanumeric() || c == '.' || c == '_'));
        let library = |word: &&str| {
            ["core.", "alloc.", "std."]
                .iter()
                .any(|p| word.starts_with(p))
        };
        used.extend(
            words
                .filter(library)
                .map(|word| word.trim_end_matches('.').to_owned()),
        );
    }
    let unexpected: Vec<_> = used
        .iter()
        .filter(|item| !CORE_USES.contains(&item.as_str()))
        .collect();
    if !unexpected.is_empty() {
        return Err(format!(
            "the core uses {unexpected:?}; if that is intended, add it to CORE_USES"
        )
        .into());
    }
    println!("the core has no dependencies and uses only {CORE_USES:?}");
    Ok(())
}

/// Every kernel image, and the first stage, fits the flash budget.
pub fn size() -> Result {
    let llvm_size = llvm_tool("llvm-size")?;

    let mut too_large = Vec::new();
    for board in BOARDS {
        build_board(board)?;
        for scenario in SCENARIOS.iter().chain([&FIRST]) {
            let image = privileged(board, scenario)?.display().to_string();
            // The second line of the output is: text data bss dec hex filename.
            let sizes = capture(&root(), &llvm_size, &[&image])?;
            let mut numbers = sizes.lines().nth(1).unwrap_or_default().split_whitespace();
            let mut next = || numbers.next().and_then(|n| n.parse::<u64>().ok());
            let (Some(text), Some(data)) = (next(), next()) else {
                return Err(format!("cannot read the size of {image}").into());
            };
            let flash = text.saturating_add(data);
            println!("{:<12} {scenario:<9} {flash:>6} bytes of flash", board.name);
            let budget = flash_budget(scenario);
            if flash > budget {
                too_large.push(format!(
                    "{} {scenario}: {flash} of {budget} bytes",
                    board.name
                ));
            }
        }
    }
    if too_large.is_empty() {
        Ok(())
    } else {
        Err(format!("over the flash budget: {}", too_large.join(", ")).into())
    }
}

/// The host tests execute at least [`LINE_COVERAGE`] percent of the lines.
pub fn coverage() -> Result {
    let args = [
        "llvm-cov",
        "--fail-under-lines",
        LINE_COVERAGE,
        "--summary-only",
    ];
    run(
        &root(),
        "cargo",
        &[
            &args[..],
            crate::MIRI_TESTED,
            crate::SAFE_TESTED,
            &["-p", "dertos-model"],
        ]
        .concat(),
    )
}

/// A second build, in another directory, gives the same images byte for
/// byte. Otherwise what was tested could not be shown to be what ships.
pub fn reproducible() -> Result {
    let second = root().join("target/reproducible");
    if second.exists() {
        fs::remove_dir_all(&second)?;
    }
    for board in BOARDS {
        build_board(board)?;
        let args = [
            &["build", "--release"],
            DEVICE_CRATES,
            // The same command as the first build: with the flag that
            // writes LLVM's code the instructions are the same, and the
            // file differs in what is not loaded.
            &["--target", board.target, "--config", EMIT],
        ]
        .concat();
        run_with(
            &root(),
            "cargo",
            &args,
            &[("CARGO_TARGET_DIR", &second.display().to_string())],
        )?;
        let mut programs = vec![privileged(board, FIRST)?];
        for scenario in SCENARIOS {
            programs.extend(images(board, scenario)?);
        }
        for first in programs {
            let again = second.join(first.strip_prefix(root().join("target"))?);
            if fs::read(&first)? != fs::read(&again)? {
                let name = first.file_name().unwrap_or_default().display();
                return Err(format!("{} {name} differs between two builds", board.name).into());
            }
        }
    }
    println!("two builds give identical images");
    Ok(())
}

/// The version of `tool` that `TOOLS_FILE` documents: in the version cell
/// of its row, what is in backticks, or else the first word.
pub fn pinned(tool: &str) -> Result<String> {
    let documented = fs::read_to_string(root().join(TOOLS_FILE))?;
    let row = documented
        .lines()
        .find(|line| line.starts_with(&format!("| {tool} |")));
    let row = row.ok_or_else(|| format!("{TOOLS_FILE} has no row for {tool}"))?;
    let cell = row.split('|').nth(2).unwrap_or_default().trim();
    let version = cell.split('`').nth(1).or(cell.split_whitespace().next());
    Ok(version.unwrap_or_default().to_owned())
}

/// The installed tools, and the versions pinned in the build files, are the
/// ones that `TOOLS_FILE` documents.
pub fn tools() -> Result {
    // Where a version can be found, and the text found there.
    type Found = Result<(String, String)>;
    let aeneas = tools_dir().join("aeneas");
    let file = |path: &Path| -> Found {
        Ok((
            path.display().to_string(),
            fs::read_to_string(root().join(path))?,
        ))
    };
    let says = |program: &str, args: &[&str]| -> Found {
        Ok((
            format!("{program} {}", args.join(" ")),
            capture(&root(), program, args)?,
        ))
    };
    let checkout = |dir: &Path| -> Found {
        Ok((
            dir.display().to_string(),
            capture(dir, "git", &["rev-parse", "HEAD"])?,
        ))
    };
    let found = [
        ("Rust (stable)", file(Path::new("rust-toolchain.toml"))?),
        ("Rust (stable)", says("rustc", &["--version"])?),
        (
            "Rust (nightly)",
            ("xtask".to_owned(), crate::MIRI_TOOLCHAIN.to_owned()),
        ),
        (
            "Rust (Ferrocene's)",
            ("xtask".to_owned(), crate::FERROCENE_RUST.to_owned()),
        ),
        (
            "Rust (Ferrocene's)",
            says(
                "rustup",
                &["run", crate::FERROCENE_RUST, "rustc", "--version"],
            )?,
        ),
        ("Lean 4", file(Path::new("proofs/lean-toolchain"))?),
        ("Aeneas", file(Path::new("proofs/lakefile.toml"))?),
        ("Aeneas", checkout(&aeneas)?),
        ("Charon", file(&aeneas.join("charon-pin"))?),
        ("Charon", checkout(&aeneas.join("charon"))?),
        ("Kani", says("cargo", &["kani", "--version"])?),
        ("QEMU", says("qemu-system-arm", &["--version"])?),
        ("QEMU", says("qemu-system-riscv32", &["--version"])?),
        ("cargo-deny", says("cargo", &["deny", "--version"])?),
        ("cargo-llvm-cov", says("cargo", &["llvm-cov", "--version"])?),
        ("cargo-mutants", says("cargo", &["mutants", "--version"])?),
    ];

    let mut problems = Vec::new();
    for (tool, (source, text)) in found {
        let version = pinned(tool)?;
        if version.is_empty() || !text.contains(&version) {
            let text = text.trim();
            problems.push(format!(
                "{tool}: {TOOLS_FILE} says {version}, but {source} says {text}"
            ));
        }
    }
    for (path, table, key, value) in SETTINGS {
        let text = fs::read_to_string(root().join(path))?;
        if !is_set(&text, table, key, value) {
            problems.push(format!(
                "{path}: `{key} = {value}` must be in [{table}] and nowhere else \
                 (docs/verification/compiler.md)"
            ));
        }
    }
    if problems.is_empty() {
        println!("the tools are the documented versions, with the documented settings");
        Ok(())
    } else {
        Err(problems.join("\n       ").into())
    }
}

/// The settings of the compiler that the reasons for trusting it rest on
/// (`docs/verification/compiler.md`): a file, a table in it, a key and its
/// value. A fault of the compiler that is known not to show with these may
/// show with others.
const SETTINGS: &[(&str, &str, &str, &str)] = &[
    ("Cargo.toml", "profile.release", "opt-level", "\"s\""),
    ("Cargo.toml", "profile.release", "lto", "true"),
    ("Cargo.toml", "profile.release", "codegen-units", "1"),
    ("Cargo.toml", "profile.release", "overflow-checks", "true"),
    (
        ".cargo/config.toml",
        "target.'cfg(target_os = \"none\")'",
        "rustflags",
        "[\"-C\", \"jump-tables=no\"]",
    ),
];

/// Whether the TOML `text` sets `key` to `value` in `table`, and sets `key`
/// nowhere else: no other profile or target takes the setting back.
fn is_set(text: &str, table: &str, key: &str, value: &str) -> bool {
    let sets = |line: &&str| line.split('=').next().is_some_and(|k| k.trim() == key);
    let in_table = text
        .lines()
        .skip_while(|line| line.trim() != format!("[{table}]"))
        .skip(1)
        .take_while(|line| !line.starts_with('['));
    in_table
        .filter(sets)
        .eq([format!("{key} = {value}").as_str()])
        && text.lines().filter(sets).count() == 1
}

#[cfg(test)]
mod tests {
    use super::is_set;

    const PROFILES: &str = "[profile.release]\nopt-level = \"s\"\noverflow-checks = true\n\n\
                            [profile.dev]\npanic = \"abort\"\n";

    #[test]
    fn a_setting_of_its_table_is_found() {
        assert!(is_set(PROFILES, "profile.release", "opt-level", "\"s\""));
        assert!(is_set(
            PROFILES,
            "profile.release",
            "overflow-checks",
            "true"
        ));
    }

    #[test]
    fn another_value_another_table_or_a_second_setting_is_refused() {
        assert!(!is_set(PROFILES, "profile.release", "opt-level", "3"));
        assert!(!is_set(PROFILES, "profile.dev", "opt-level", "\"s\""));
        assert!(!is_set(PROFILES, "profile.release", "lto", "true"));
        let twice = format!("{PROFILES}opt-level = 3\n");
        assert!(!is_set(&twice, "profile.release", "opt-level", "\"s\""));
    }
}
