//! Requirements traceability.
//!
//! Requirements live in `docs/requirements/*.toml`. Source files point back
//! at them with tagged comments:
//!
//! ```text
//! // IMPLEMENTS: REQ-SCHED-001      on the code that implements it
//! // TESTS: REQ-SCHED-001           on a test
//! // MODEL-CHECKS: REQ-MPU-001      on a Kani harness
//! -- PROVES: REQ-SCHED-001          on a Lean theorem
//! ```
//!
//! The check fails if a requirement lacks an implementation, lacks evidence
//! for one of the verification methods it declares, or if a tag names a
//! requirement that does not exist.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use serde::Deserialize;

use crate::{Result, root};

const REQUIREMENTS_DIR: &str = "docs/requirements";

/// Directories scanned for tags, with the file extension scanned in each.
const SOURCES: &[(&str, &str)] = &[
    ("crates", "rs"),
    ("boards", "rs"),
    ("proofs/DeRTOS", "lean"),
];

const IMPLEMENTS: &str = "IMPLEMENTS";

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
    /// The requirement itself; read by people, not by this tool.
    #[serde(rename = "text")]
    _text: String,
    verification: Vec<Method>,
}

#[derive(Deserialize, Clone, Copy)]
#[serde(rename_all = "kebab-case")]
enum Method {
    Proof,
    ModelCheck,
    Test,
}

impl Method {
    const ALL: [Method; 3] = [Method::Proof, Method::ModelCheck, Method::Test];

    /// The comment tag that marks evidence of this kind.
    fn tag(self) -> &'static str {
        match self {
            Method::Proof => "PROVES",
            Method::ModelCheck => "MODEL-CHECKS",
            Method::Test => "TESTS",
        }
    }
}

/// For each tag, the requirement IDs it was found with.
type Tags = BTreeMap<&'static str, BTreeSet<String>>;

pub fn check() -> Result {
    let requirements = load_requirements()?;
    let mut tags = Tags::new();
    for (dir, extension) in SOURCES {
        scan(&root().join(dir), extension, &mut tags)?;
    }

    let has = |tag: &str, id: &str| tags.get(tag).is_some_and(|ids| ids.contains(id));
    let mut problems = Vec::new();

    println!(
        "{:<14} {:<5} {:<6} {:<6} {:<5} title",
        "requirement", "impl", "proof", "model", "test"
    );
    for requirement in &requirements {
        let id = requirement.id.as_str();
        let cell = |tag| if has(tag, id) { "yes" } else { "-" };
        println!(
            "{id:<14} {:<5} {:<6} {:<6} {:<5} {}",
            cell(IMPLEMENTS),
            cell(Method::Proof.tag()),
            cell(Method::ModelCheck.tag()),
            cell(Method::Test.tag()),
            requirement.title,
        );
        if !has(IMPLEMENTS, id) {
            problems.push(format!("{id} has no {IMPLEMENTS} tag"));
        }
        for method in &requirement.verification {
            if !has(method.tag(), id) {
                problems.push(format!(
                    "{id} declares evidence it lacks: no {} tag",
                    method.tag()
                ));
            }
        }
    }

    let known: BTreeSet<&str> = requirements.iter().map(|r| r.id.as_str()).collect();
    for (tag, ids) in &tags {
        for id in ids.iter().filter(|id| !known.contains(id.as_str())) {
            problems.push(format!("{tag} tag names unknown requirement {id}"));
        }
    }

    if problems.is_empty() {
        Ok(())
    } else {
        Err(problems.join("\n       ").into())
    }
}

fn load_requirements() -> Result<Vec<Requirement>> {
    let mut requirements = Vec::new();
    let mut paths: Vec<_> = fs::read_dir(root().join(REQUIREMENTS_DIR))?
        .map(|entry| entry.map(|e| e.path()))
        .collect::<std::io::Result<_>>()?;
    paths.sort();
    for path in paths
        .iter()
        .filter(|p| p.extension().is_some_and(|e| e == "toml"))
    {
        let file: RequirementsFile = toml::from_str(&fs::read_to_string(path)?)
            .map_err(|error| format!("{}: {error}", path.display()))?;
        requirements.extend(file.requirement);
    }
    let mut ids = BTreeSet::new();
    for requirement in &requirements {
        if !ids.insert(&requirement.id) {
            return Err(format!("requirement {} is defined twice", requirement.id).into());
        }
    }
    Ok(requirements)
}

/// Collects every `TAG: REQ-...` in the files with `extension` below `dir`.
fn scan(dir: &Path, extension: &str, tags: &mut Tags) -> Result {
    let entries = fs::read_dir(dir).map_err(|error| format!("{}: {error}", dir.display()))?;
    for entry in entries {
        let path = entry?.path();
        if path.is_dir() {
            scan(&path, extension, tags)?;
        } else if path.extension().is_some_and(|e| e == extension) {
            for line in fs::read_to_string(&path)?.lines() {
                let all_tags = Method::ALL.map(Method::tag).into_iter().chain([IMPLEMENTS]);
                for tag in all_tags {
                    if let Some(id) = tagged_id(line, tag) {
                        tags.entry(tag).or_default().insert(id.to_owned());
                    }
                }
            }
        }
    }
    Ok(())
}

/// Returns the requirement ID if `line` is a comment of the form
/// `<comment marker> TAG: REQ-...`.
fn tagged_id<'a>(line: &'a str, tag: &str) -> Option<&'a str> {
    let comment = line
        .trim_start()
        .strip_prefix("//")
        .or(line.trim_start().strip_prefix("--"))?;
    let id = comment
        .trim_start()
        .strip_prefix(tag)?
        .strip_prefix(':')?
        .trim();
    id.starts_with("REQ-").then_some(id)
}
