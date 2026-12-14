//! Requirements traceability.
//!
//! Requirements live in `docs/requirements/*.toml`. Source files point back
//! at them with tagged comments, each directly above the item it speaks of:
//!
//! ```text
//! // IMPLEMENTS: REQ-SCHED-001      on a Rust item that implements it
//! // TESTS: REQ-SCHED-001           on a `#[test]` function, a scenario, or
//!                                   a check of this tool
//! // MODEL-CHECKS: REQ-MPU-001      on a `#[kani::proof]` function
//! -- PROVES: REQ-SCHED-001          on a theorem in `proofs/DeRTOS/Proofs`
//! ```
//!
//! `cargo xtask trace` fails if
//!
//! - a requirement lacks an implementation, or evidence of a kind it
//!   declares;
//! - a tag names an unknown requirement, or is not on an item of the right
//!   kind (a `PROVES` tag on a definition proves nothing);
//! - a test is ignored;
//! - a hazard or threat names an unknown requirement, or names neither a
//!   requirement, nor a check of this tool, nor the phase that will deal
//!   with it; or a requirement answers no hazard or threat;
//! - a public function of the core has no theorem `<name>_spec` that proves
//!   it free of runtime errors;
//! - anything a reviewer has accepted has changed since: the text of a
//!   requirement, the items that implement or verify it, the statement of a
//!   theorem, or a specification. `LOCK_FILE` records what was accepted;
//!   `cargo xtask trace accept` records the current state after review.
//!
//! It also writes `target/trace-report.md`, which puts each requirement next
//! to the statements of its theorems, for that review.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::path::Path;

use serde::Deserialize;

use crate::{Result, root};

const REQUIREMENTS_DIR: &str = "docs/requirements";
const LOCK_FILE: &str = "docs/requirements/trace.lock";
const REPORT_FILE: &str = "target/trace-report.md";
const PROOFS_DIR: &str = "proofs/DeRTOS/Proofs";
const SPEC_DIR: &str = "proofs/DeRTOS/Spec";

/// Directories scanned for tags, with the file extension scanned in each.
const SOURCES: &[(&str, &str)] = &[
    ("crates", "rs"),
    ("boards", "rs"),
    ("xtask", "rs"),
    ("proofs/DeRTOS", "lean"),
];

/// The crate that is proven, and the requirement that each of its public
/// functions must be proven to meet by a theorem named after it.
const CORE_DIR: &str = "crates/dertos-core/src";
const NO_RUNTIME_ERRORS: &str = "REQ-KRN-001";

/// Where scenarios live: a `TESTS` tag there is on a task, not a `#[test]`.
const SCENARIOS_DIR: &str = "boards/";

/// Where the checks of this tool live, some of which test what runs on a
/// board, such as `cargo xtask inject`.
const CHECKS_DIR: &str = "xtask/";

/// The analyses whose table rows must point at requirements, with the prefix
/// of their row IDs.
const ANALYSES: &[(&str, &str)] = &[
    ("docs/safety/hazard-analysis.md", "HAZ-"),
    ("docs/security/threat-model.md", "THR-"),
];

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RequirementsFile {
    requirement: Vec<Requirement>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Requirement {
    id: String,
    title: String,
    text: String,
    verification: Vec<Kind>,
}

/// What a tag says about the item below it.
#[derive(Deserialize, Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[serde(rename_all = "kebab-case")]
enum Kind {
    #[serde(skip)]
    Implements,
    #[serde(rename = "proof")]
    Proves,
    #[serde(rename = "model-check")]
    ModelChecks,
    #[serde(rename = "test")]
    Tests,
}

impl Kind {
    const ALL: [Kind; 4] = [
        Kind::Implements,
        Kind::Proves,
        Kind::ModelChecks,
        Kind::Tests,
    ];

    fn tag(self) -> &'static str {
        match self {
            Kind::Implements => "IMPLEMENTS",
            Kind::Proves => "PROVES",
            Kind::ModelChecks => "MODEL-CHECKS",
            Kind::Tests => "TESTS",
        }
    }

    /// What the item below a tag of this kind must be.
    fn expects(self) -> &'static str {
        match self {
            Kind::Implements => "a Rust item",
            Kind::Proves => "a theorem in proofs/DeRTOS/Proofs",
            Kind::ModelChecks => "a `#[kani::proof]` function",
            Kind::Tests => {
                "a `#[test]` function, a task of a scenario in boards/ or a check in xtask/"
            }
        }
    }
}

/// A tag that was found on an item: `item` of `file` has to do with
/// requirement `id`.
#[derive(Debug, PartialEq, Eq)]
struct Link {
    kind: Kind,
    id: String,
    file: String,
    item: String,
    /// For a theorem, its statement.
    statement: Option<String>,
}

pub fn check() -> Result {
    let (lock, problems) = current_state()?;
    let accepted = fs::read_to_string(root().join(LOCK_FILE)).unwrap_or_default();
    let changed = changed_sections(&accepted, &lock);
    report(problems.into_iter().chain(changed.into_iter().map(|section| {
        format!("{section} differs from what was accepted; review it, then run `cargo xtask trace accept`")
    })))
}

/// Records the current state as reviewed.
pub fn accept() -> Result {
    let (lock, problems) = current_state()?;
    report(problems)?;
    fs::write(root().join(LOCK_FILE), lock)?;
    println!("recorded in {LOCK_FILE}");
    Ok(())
}

fn report(problems: impl IntoIterator<Item = String>) -> Result {
    let problems: Vec<_> = problems.into_iter().collect();
    if problems.is_empty() {
        Ok(())
    } else {
        Err(problems.join("\n       ").into())
    }
}

/// Reads everything, prints the matrix, writes the report, and returns the
/// lock that describes the current state together with the problems found.
fn current_state() -> Result<(String, Vec<String>)> {
    let requirements = load_requirements()?;
    let mut links = Vec::new();
    let mut problems = Vec::new();
    for (dir, extension) in SOURCES {
        for (file, source) in files_below(&root().join(dir), extension)? {
            links_in(&file, &source, &mut links, &mut problems);
        }
    }
    links.sort_by(|a, b| (&a.id, a.kind, &a.file, &a.item).cmp(&(&b.id, b.kind, &b.file, &b.item)));

    problems.extend(matrix(&requirements, &links));
    for (file, source) in files_below(&root().join(CORE_DIR), "rs")? {
        problems.extend(unproven_functions(&file, &source, &links));
    }
    for (file, prefix) in ANALYSES {
        let analysis = fs::read_to_string(root().join(file))?;
        problems.extend(analysis_problems(file, prefix, &analysis, &requirements));
    }
    let analyses: Vec<_> = ANALYSES.iter().map(|(file, _)| root().join(file)).collect();
    let mut answered = BTreeSet::new();
    for path in &analyses {
        answered.extend(requirement_ids(&fs::read_to_string(path)?));
    }
    for requirement in requirements.iter().filter(|r| !answered.contains(&r.id)) {
        problems.push(format!(
            "{} answers no hazard and no threat",
            requirement.id
        ));
    }

    let specifications = files_below(&root().join(SPEC_DIR), "lean")?;
    fs::write(
        root().join(REPORT_FILE),
        review_report(&requirements, &links),
    )?;
    Ok((lock(&requirements, &links, &specifications), problems))
}

/// Prints which requirement has what, and returns what is missing or wrong.
fn matrix(requirements: &[Requirement], links: &[Link]) -> Vec<String> {
    let has = |kind, id: &str| links.iter().any(|link| link.kind == kind && link.id == id);
    let mut problems = Vec::new();

    println!(
        "{:<14} {:<5} {:<6} {:<6} {:<5} title",
        "requirement", "impl", "proof", "model", "test"
    );
    for requirement in requirements {
        let id = requirement.id.as_str();
        let cell = |kind| if has(kind, id) { "yes" } else { "-" };
        let [implements, proves, model_checks, tests] = Kind::ALL.map(cell);
        println!(
            "{id:<14} {implements:<5} {proves:<6} {model_checks:<6} {tests:<5} {}",
            requirement.title
        );

        if !has(Kind::Implements, id) {
            problems.push(format!("{id} has no {} tag", Kind::Implements.tag()));
        }
        for kind in requirement
            .verification
            .iter()
            .filter(|kind| !has(**kind, id))
        {
            problems.push(format!(
                "{id} declares evidence it lacks: no {} tag",
                kind.tag()
            ));
        }
    }
    for link in links
        .iter()
        .filter(|link| requirements.iter().all(|r| r.id != link.id))
    {
        let (tag, id, file) = (link.kind.tag(), &link.id, &link.file);
        problems.push(format!("{file}: {tag} tag names unknown requirement {id}"));
    }
    problems
}

fn load_requirements() -> Result<Vec<Requirement>> {
    let mut requirements = Vec::new();
    for (file, content) in files_below(&root().join(REQUIREMENTS_DIR), "toml")? {
        let parsed: RequirementsFile =
            toml::from_str(&content).map_err(|error| format!("{file}: {error}"))?;
        requirements.extend(parsed.requirement);
    }
    let mut ids = BTreeSet::new();
    for requirement in &requirements {
        if !ids.insert(&requirement.id) {
            return Err(format!("requirement {} is defined twice", requirement.id).into());
        }
    }
    Ok(requirements)
}

/// Every file with `extension` below `dir`, as its path from the repository
/// root and its content, in the order of the paths.
fn files_below(dir: &Path, extension: &str) -> Result<Vec<(String, String)>> {
    let mut files = Vec::new();
    let entries = fs::read_dir(dir).map_err(|error| format!("{}: {error}", dir.display()))?;
    for entry in entries {
        let path = entry?.path();
        if path.is_dir() {
            files.extend(files_below(&path, extension)?);
        } else if path.extension().is_some_and(|e| e == extension) {
            let relative = path
                .strip_prefix(root())
                .unwrap_or(&path)
                .display()
                .to_string();
            files.push((relative, fs::read_to_string(&path)?));
        }
    }
    files.sort();
    Ok(files)
}

/// Finds the tags in `source` and what each is attached to.
///
/// A tag belongs to the first line below it that is neither a comment nor
/// an attribute. That line must begin an item of the kind the tag expects.
fn links_in(file: &str, source: &str, links: &mut Vec<Link>, problems: &mut Vec<String>) {
    let lean = file.ends_with(".lean");
    let lines: Vec<&str> = source.lines().map(str::trim).collect();
    let mut pending: Vec<(Kind, &str, usize)> = Vec::new();
    let mut attributes = String::new();
    let mut in_block_comment = false;

    for (index, line) in lines.iter().enumerate() {
        let number = index.saturating_add(1);
        if !lean && line.starts_with("#[ignore") {
            problems.push(format!("{file}:{number}: a test is ignored"));
        }
        if in_block_comment {
            in_block_comment = !line.contains("-/");
        } else if let Some((kind, id)) = tag(line) {
            pending.push((kind, id, number));
        } else if pending.is_empty() {
            // Not below a tag: nothing to do.
        } else if line.starts_with("/-") {
            in_block_comment = !line.contains("-/");
        } else if line.starts_with("#[") || line.starts_with("@[") {
            attributes.push_str(line);
        } else if !(line.starts_with("//") || line.starts_with("--")) {
            let item = item(line, lean);
            let statement = lines.get(index..).map(statement);
            for (kind, id, at) in pending.drain(..) {
                match item.filter(|item| fits(kind, file, item.0, &attributes)) {
                    Some((keyword, name)) => links.push(Link {
                        kind,
                        id: id.to_owned(),
                        file: file.to_owned(),
                        item: format!("{keyword} {name}"),
                        statement: statement.clone().filter(|_| kind == Kind::Proves),
                    }),
                    None => problems.push(format!(
                        "{file}:{at}: {} tag is not on {}",
                        kind.tag(),
                        kind.expects()
                    )),
                }
            }
            attributes.clear();
        }
    }
    for (kind, _, at) in pending {
        problems.push(format!(
            "{file}:{at}: {} tag is not on {}",
            kind.tag(),
            kind.expects()
        ));
    }
}

/// Returns the kind and requirement ID if `line` is a comment of the form
/// `<comment marker> TAG: REQ-...`.
fn tag(line: &str) -> Option<(Kind, &str)> {
    let comment = line
        .strip_prefix("//")
        .or(line.strip_prefix("--"))?
        .trim_start();
    Kind::ALL.into_iter().find_map(|kind| {
        let id = comment.strip_prefix(kind.tag())?.strip_prefix(':')?.trim();
        id.starts_with("REQ-").then_some((kind, id))
    })
}

/// The keyword and name of the item that `line` begins, if it begins one.
fn item(line: &str, lean: bool) -> Option<(&str, &str)> {
    const RUST: [&str; 9] = [
        "fn", "struct", "enum", "mod", "trait", "type", "static", "const", "impl",
    ];
    const LEAN: [&str; 5] = ["theorem", "def", "abbrev", "structure", "inductive"];
    let keywords: &[&str] = if lean { &LEAN } else { &RUST };

    let mut words = line.split_whitespace().peekable();
    while let Some(word) = words.next() {
        // `const fn` is a function, not a constant.
        let qualifier = word == "const" && words.peek() == Some(&"fn");
        if keywords.contains(&word) && !qualifier {
            let rest = words.next()?;
            let end = rest.find(|c: char| !(c.is_alphanumeric() || "_.'".contains(c)));
            return Some((word, rest.get(..end.unwrap_or(rest.len()))?));
        }
    }
    None
}

/// Whether an item with `keyword` and `attributes` in `file` is what a tag
/// of `kind` must be on.
fn fits(kind: Kind, file: &str, keyword: &str, attributes: &str) -> bool {
    let lean = file.ends_with(".lean");
    match kind {
        Kind::Implements => !lean,
        Kind::Proves => lean && file.starts_with(PROOFS_DIR) && keyword == "theorem",
        Kind::ModelChecks => keyword == "fn" && attributes.contains("#[kani::proof]"),
        Kind::Tests => {
            let elsewhere = [SCENARIOS_DIR, CHECKS_DIR];
            let elsewhere = elsewhere.iter().any(|dir| file.starts_with(dir));
            keyword == "fn" && (attributes.contains("#[test]") || elsewhere)
        }
    }
}

/// The statement of the theorem that starts at the first of `lines`: all
/// text up to the `:=` that begins its proof, with spaces normalised.
fn statement(lines: &[&str]) -> String {
    let mut text = String::new();
    for line in lines {
        let (before, proof_begins) = match line.split_once(":=") {
            Some((before, _)) => (before, true),
            None => (*line, false),
        };
        text.extend(before.split_whitespace().flat_map(|word| [word, " "]));
        if proof_begins {
            break;
        }
    }
    text.trim_end().to_owned()
}

/// The public functions in a source file of the core that no theorem
/// `<name>_spec` proves free of runtime errors. A function added to the core
/// without its proof is caught here.
fn unproven_functions(file: &str, source: &str, links: &[Link]) -> Vec<String> {
    let functions = source
        .lines()
        .filter_map(|line| line.strip_prefix("pub fn "));
    let names = functions.filter_map(|rest| rest.split('(').next());
    let proven = |name: &str| {
        let theorem = format!("theorem {name}_spec");
        let is_proof = |link: &&Link| link.kind == Kind::Proves && link.id == NO_RUNTIME_ERRORS;
        links
            .iter()
            .filter(is_proof)
            .any(|link| link.item == theorem)
    };
    let tag = Kind::Proves.tag();
    names
        .filter(|name| !proven(name))
        .map(|name| {
            format!("{file}: `{name}` has no theorem `{name}_spec` with {tag}: {NO_RUNTIME_ERRORS}")
        })
        .collect()
}

/// The requirement IDs that appear in `text`.
fn requirement_ids(text: &str) -> BTreeSet<String> {
    text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '-'))
        .filter(|word| word.starts_with("REQ-"))
        .map(str::to_owned)
        .collect()
}

/// Checks the rows of an analysis table whose ID starts with `prefix`: each
/// names known requirements, or else a check of this tool or the phase that
/// will deal with it.
fn analysis_problems(
    file: &str,
    prefix: &str,
    analysis: &str,
    requirements: &[Requirement],
) -> Vec<String> {
    let mut problems = Vec::new();
    let rows = analysis.lines().filter_map(|line| line.strip_prefix("| "));
    for row in rows.filter(|row| row.starts_with(prefix)) {
        let entry = row.split(' ').next().unwrap_or_default();
        let ids = requirement_ids(row);
        for id in ids
            .iter()
            .filter(|id| requirements.iter().all(|r| r.id != **id))
        {
            problems.push(format!("{file}: {entry} names unknown requirement {id}"));
        }
        if ids.is_empty() && !row.contains("Phase ") && !row.contains("`cargo xtask ") {
            problems.push(format!(
                "{file}: {entry} names no requirement, check or phase"
            ));
        }
    }
    problems
}

/// Describes what a reviewer accepts: per requirement its text and the
/// items linked to it, and the specifications. Texts appear as fingerprints,
/// so that a change is visible without repeating them.
fn lock(
    requirements: &[Requirement],
    links: &[Link],
    specifications: &[(String, String)],
) -> String {
    let mut lock = String::from(
        "# What was reviewed and accepted. `cargo xtask trace` fails when the\n\
         # requirements, the items linked to them, the theorem statements or the\n\
         # specifications no longer match this file. After reviewing a change, run\n\
         # `cargo xtask trace accept`. Do not edit by hand.\n",
    );
    // Writing to a `String` cannot fail.
    for requirement in requirements {
        let Requirement {
            id,
            title,
            text,
            verification,
        } = requirement;
        let content = format!("{title}\n{text}\n{verification:?}");
        let _ = write!(
            lock,
            "\n[{id}]\nrequirement = \"{}\"\n",
            fingerprint(&content)
        );
        for link in links.iter().filter(|link| link.id == *id) {
            let Link {
                kind,
                file,
                item,
                statement,
                ..
            } = link;
            let _ = write!(lock, "{} = \"{file}: {item}", kind.tag());
            if let Some(statement) = statement {
                let _ = write!(lock, " {}", fingerprint(statement));
            }
            lock.push_str("\"\n");
        }
    }
    lock.push_str("\n[specification]\n");
    for (file, content) in specifications {
        let _ = writeln!(lock, "\"{file}\" = \"{}\"", fingerprint(content));
    }
    lock
}

/// The sections (`[name]` and the lines below it) that differ between two
/// locks, or exist in only one of them.
fn changed_sections(accepted: &str, current: &str) -> Vec<String> {
    fn sections(lock: &str) -> BTreeMap<&str, Vec<&str>> {
        let mut sections = BTreeMap::new();
        let mut name = None;
        for line in lock
            .lines()
            .filter(|line| !line.is_empty() && !line.starts_with('#'))
        {
            match line
                .strip_prefix('[')
                .and_then(|rest| rest.strip_suffix(']'))
            {
                Some(header) => name = Some(header),
                None => {
                    if let Some(name) = name {
                        sections.entry(name).or_insert_with(Vec::new).push(line);
                    }
                }
            }
        }
        sections
    }
    let (accepted, current) = (sections(accepted), sections(current));
    let names: BTreeSet<_> = accepted.keys().chain(current.keys()).collect();
    names
        .into_iter()
        .filter(|name| accepted.get(*name) != current.get(*name))
        .map(|name| (*name).to_owned())
        .collect()
}

/// A short fingerprint of `text` (64-bit FNV-1a). It shows that a text has
/// changed; it is not a protection against deliberate forgery.
fn fingerprint(text: &str) -> String {
    let hash = text.bytes().fold(0xcbf2_9ce4_8422_2325_u64, |hash, byte| {
        (hash ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01b3)
    });
    format!("{hash:016x}")
}

/// For the reviewer: each requirement with what is linked to it, and the
/// statements of its theorems in full.
fn review_report(requirements: &[Requirement], links: &[Link]) -> String {
    let mut report = String::from("# Traceability report\n\nGenerated by `cargo xtask trace`.\n");
    // Writing to a `String` cannot fail.
    for requirement in requirements {
        let Requirement {
            id, title, text, ..
        } = requirement;
        let _ = write!(report, "\n## {id}: {title}\n\n{}\n\n", text.trim());
        for link in links.iter().filter(|link| link.id == *id) {
            let _ = writeln!(
                report,
                "- {}: `{}` in `{}`",
                link.kind.tag(),
                link.item,
                link.file
            );
            if let Some(statement) = &link.statement {
                let _ = writeln!(report, "\n  ```lean\n  {statement}\n  ```");
            }
        }
    }
    report
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scan(file: &str, source: &str) -> (Vec<Link>, Vec<String>) {
        let (mut links, mut problems) = (Vec::new(), Vec::new());
        links_in(file, source, &mut links, &mut problems);
        (links, problems)
    }

    fn requirement(id: &str) -> Requirement {
        Requirement {
            id: id.to_owned(),
            title: String::new(),
            text: String::new(),
            verification: vec![Kind::Tests],
        }
    }

    #[test]
    fn a_tag_belongs_to_the_item_below_its_comments_and_attributes() {
        let source = "// TESTS: REQ-A-001\n/// Doc.\n#[test]\nfn works() {}\n";
        let (links, problems) = scan("crates/x/src/lib.rs", source);
        assert!(problems.is_empty(), "{problems:?}");
        assert_eq!(links.len(), 1);
        assert_eq!(
            (links[0].kind, links[0].item.as_str()),
            (Kind::Tests, "fn works")
        );
    }

    #[test]
    fn several_tags_can_share_one_item() {
        let source = "// IMPLEMENTS: REQ-A-001\n// IMPLEMENTS: REQ-A-002\npub const fn f() {}\n";
        let (links, problems) = scan("crates/x/src/lib.rs", source);
        assert!(problems.is_empty(), "{problems:?}");
        assert_eq!(
            links
                .iter()
                .map(|link| link.id.as_str())
                .collect::<Vec<_>>(),
            ["REQ-A-001", "REQ-A-002"]
        );
        assert!(links.iter().all(|link| link.item == "fn f"));
    }

    #[test]
    fn a_tag_on_nothing_is_a_problem() {
        let (links, problems) = scan("crates/x/src/lib.rs", "// TESTS: REQ-A-001\n\nfn f() {}\n");
        assert!(links.is_empty());
        assert_eq!(problems.len(), 1);
        let (_, problems) = scan("crates/x/src/lib.rs", "fn f() {}\n// TESTS: REQ-A-001\n");
        assert_eq!(problems.len(), 1);
    }

    #[test]
    fn a_test_tag_needs_a_test_a_scenario_or_a_check() {
        let plain = "// TESTS: REQ-A-001\nfn helper() {}\n";
        assert_eq!(scan("crates/x/src/lib.rs", plain).1.len(), 1);
        assert!(scan("boards/qemu/src/bin/s.rs", plain).1.is_empty());
        assert!(scan("xtask/src/inject.rs", plain).1.is_empty());
    }

    #[test]
    fn an_ignored_test_is_a_problem() {
        let source = "// TESTS: REQ-A-001\n#[test]\n#[ignore]\nfn later() {}\n";
        assert_eq!(scan("crates/x/src/lib.rs", source).1.len(), 1);
    }

    #[test]
    fn a_model_check_tag_needs_a_kani_harness() {
        let harness = "// MODEL-CHECKS: REQ-A-001\n#[kani::proof]\n#[kani::unwind(5)]\nfn h() {}\n";
        assert!(scan("crates/x/src/lib.rs", harness).1.is_empty());
        let test = "// MODEL-CHECKS: REQ-A-001\n#[test]\nfn h() {}\n";
        assert_eq!(scan("crates/x/src/lib.rs", test).1.len(), 1);
    }

    #[test]
    fn a_proof_tag_needs_a_theorem_among_the_proofs() {
        let theorem = "-- PROVES: REQ-A-001\n/-- Doc\nover two lines. -/\n@[step]\ntheorem t (x : Nat) :\n    x = x := by\n  rfl\n";
        let (links, problems) = scan("proofs/DeRTOS/Proofs/A.lean", theorem);
        assert!(problems.is_empty(), "{problems:?}");
        assert_eq!(links[0].item, "theorem t");
        assert_eq!(
            links[0].statement.as_deref(),
            Some("theorem t (x : Nat) : x = x")
        );

        // A definition proves nothing, and neither does a theorem elsewhere.
        let definition = "-- PROVES: REQ-A-001\ndef t : Nat := 0\n";
        assert_eq!(scan("proofs/DeRTOS/Proofs/A.lean", definition).1.len(), 1);
        assert_eq!(scan("proofs/DeRTOS/Spec/A.lean", theorem).1.len(), 1);
    }

    #[test]
    fn the_lock_changes_with_a_statement_a_text_or_a_specification() {
        let requirements = [requirement("REQ-A-001")];
        let link = |statement: &str| Link {
            kind: Kind::Proves,
            id: "REQ-A-001".to_owned(),
            file: "p.lean".to_owned(),
            item: "theorem t".to_owned(),
            statement: Some(statement.to_owned()),
        };
        let spec = |content: &str| [("s.lean".to_owned(), content.to_owned())];
        let accepted = lock(&requirements, &[link("x = x")], &spec("def"));

        assert!(changed_sections(&accepted, &accepted).is_empty());
        let weaker = lock(&requirements, &[link("True")], &spec("def"));
        assert_eq!(changed_sections(&accepted, &weaker), ["REQ-A-001"]);
        let respecified = lock(&requirements, &[link("x = x")], &spec("def'"));
        assert_eq!(changed_sections(&accepted, &respecified), ["specification"]);
        let mut reworded = [requirement("REQ-A-001")];
        reworded[0].text = "something else".to_owned();
        let reworded = lock(&reworded, &[link("x = x")], &spec("def"));
        assert_eq!(changed_sections(&accepted, &reworded), ["REQ-A-001"]);
        assert_eq!(
            changed_sections("", &accepted),
            ["REQ-A-001", "specification"]
        );
    }

    #[test]
    fn an_analysis_row_needs_a_known_requirement_or_a_phase() {
        let requirements = [requirement("REQ-A-001")];
        let check = |row: &str| analysis_problems("h.md", "HAZ-", row, &requirements).len();
        assert_eq!(check("| HAZ-01 | bad | fixed | REQ-A-001 |"), 0);
        assert_eq!(
            check("| HAZ-02 | bad | Phase 5: budgets | not yet written |"),
            0
        );
        assert_eq!(check("| HAZ-03 | bad | fixed | REQ-A-002 |"), 1);
        assert_eq!(check("| HAZ-04 | bad | some day | |"), 1);
        assert_eq!(check("| HAZ-05 | bad | checked | `cargo xtask deny` |"), 0);
        assert_eq!(check("| ID | Hazard |"), 0);
    }

    #[test]
    fn a_public_core_function_needs_its_theorem() {
        let source = "pub fn step(tasks: &mut [Task]) {}\nfn helper() {}\n    pub fn nested() {}\n";
        let link = |item: &str| Link {
            kind: Kind::Proves,
            id: NO_RUNTIME_ERRORS.to_owned(),
            file: "p.lean".to_owned(),
            item: item.to_owned(),
            statement: None,
        };
        assert!(unproven_functions("k.rs", source, &[link("theorem step_spec")]).is_empty());
        assert_eq!(
            unproven_functions("k.rs", source, &[link("theorem other_spec")]).len(),
            1
        );
        assert_eq!(unproven_functions("k.rs", source, &[]).len(), 1);
    }

    #[test]
    fn missing_evidence_and_unknown_requirements_are_problems() {
        let requirements = [requirement("REQ-A-001")];
        let link = |kind, id: &str| Link {
            kind,
            id: id.to_owned(),
            file: "f.rs".to_owned(),
            item: "fn f".to_owned(),
            statement: None,
        };
        let complete = [
            link(Kind::Implements, "REQ-A-001"),
            link(Kind::Tests, "REQ-A-001"),
        ];
        assert!(matrix(&requirements, &complete).is_empty());
        assert_eq!(matrix(&requirements, &complete[..1]).len(), 1);
        assert_eq!(matrix(&requirements, &complete[1..]).len(), 1);
        let stray = [
            link(Kind::Implements, "REQ-A-001"),
            link(Kind::Tests, "REQ-A-001"),
            link(Kind::Tests, "REQ-B-001"),
        ];
        assert_eq!(matrix(&requirements, &stray).len(), 1);
    }
}
