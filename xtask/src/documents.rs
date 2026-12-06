//! Checks on the documents in `README.md` and `docs/`.

use std::fs;
use std::path::{Path, PathBuf};

use crate::{Result, root};

/// The sections every document starts with, in this order.
const OPENING: [&str; 2] = ["## TL;DR", "## ELI5"];

/// Fails if a document does not start with the sections in [`OPENING`].
pub fn check() -> Result {
    let mut documents = vec![root().join("README.md")];
    collect(&root().join("docs"), &mut documents)?;
    documents.sort();

    let mut problems = Vec::new();
    for path in &documents {
        if !opens_properly(&fs::read_to_string(path)?) {
            problems.push(format!(
                "{} does not start with the sections {}",
                path.strip_prefix(root()).unwrap_or(path).display(),
                OPENING.join(" and "),
            ));
        }
    }
    if problems.is_empty() {
        println!(
            "{} documents start with {}",
            documents.len(),
            OPENING.join(" and ")
        );
        Ok(())
    } else {
        Err(problems.join("\n       ").into())
    }
}

/// Whether the first sections of `document` are the ones in [`OPENING`].
fn opens_properly(document: &str) -> bool {
    let sections = document.lines().filter(|line| line.starts_with("## "));
    sections.take(OPENING.len()).eq(OPENING)
}

/// Adds every Markdown file below `dir` to `found`.
fn collect(dir: &Path, found: &mut Vec<PathBuf>) -> Result {
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            collect(&path, found)?;
        } else if path.extension().is_some_and(|extension| extension == "md") {
            found.push(path);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn accepts_a_document_that_opens_with_both_sections() {
        assert!(opens_properly(
            "# Title\n\n## TL;DR\n\nx\n\n## ELI5\n\ny\n\n## More\n"
        ));
    }

    #[test]
    fn rejects_a_missing_or_misplaced_section() {
        assert!(!opens_properly("# Title\n\n## Context\n"));
        assert!(!opens_properly(
            "# Title\n\n## TL;DR\n\n## Context\n\n## ELI5\n"
        ));
        assert!(!opens_properly("# Title\n\n## ELI5\n\n## TL;DR\n"));
        assert!(!opens_properly(""));
    }
}
