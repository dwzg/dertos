//! The constructs of the language that the shipped code uses, each with a
//! test of its own that runs on the three targets (ADR 0031, step 2).

use crate::{Result, files, root};
use dertos_constructs::TESTS;
use std::collections::BTreeMap;
use std::fmt::{self, Debug, Write};
use std::fs;
use syn::punctuated::Punctuated;
use syn::visit::{self, Visit};

/// The crates whose code is in a device that runs DeRTOS.
const SHIPPED: &[&str] = &[
    "crates/dertos-core",
    "crates/dertos-kernel",
    "crates/dertos-boot",
    "crates/dertos-user",
    "crates/dertos-arch-cortex-m",
    "crates/dertos-arch-riscv32",
    "crates/dertos-semihosting",
    "boards/qemu",
];

/// Takes the first word of what is written to it, and then no more.
struct First(String);

impl Write for First {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        let word = |c: char| c.is_alphanumeric() || c == ':';
        let end = text.find(|c| !word(c));
        self.0
            .push_str(text.get(..end.unwrap_or(text.len())).unwrap_or_default());
        if end.is_some() {
            Err(fmt::Error)
        } else {
            Ok(())
        }
    }
}

/// The kind of a piece of syntax: the name of its variant, as the parser
/// prints it.
fn kind(syntax: &dyn Debug) -> String {
    let mut first = First(String::new());
    // It ends early on purpose.
    let _ = write!(first, "{syntax:?}");
    first.0
}

/// Whether the attributes say that the item is not built for a device.
fn left_out(attributes: &[syn::Attribute]) -> bool {
    attributes.iter().any(|attribute| {
        let about = attribute.meta.require_list().ok();
        let about = about
            .map(|list| list.tokens.to_string())
            .unwrap_or_default();
        attribute.path().is_ident("cfg") && (about == "test" || about == "kani")
    })
}

/// What `matches!` takes: a value, a pattern, and a condition if there is
/// one.
fn matched(
    input: syn::parse::ParseStream,
) -> syn::Result<(syn::Expr, syn::Pat, Option<syn::Expr>)> {
    let value = input.parse()?;
    input.parse::<syn::Token![,]>()?;
    let pattern = syn::Pat::parse_multi_with_leading_vert(input)?;
    let guard = match input.parse::<Option<syn::Token![if]>>()? {
        Some(_) => Some(input.parse()?),
        None => None,
    };
    input.parse::<Option<syn::Token![,]>>()?;
    Ok((value, pattern, guard))
}

/// The kinds of syntax found, each with the first place it was found at.
struct Found<'a> {
    file: &'a str,
    kinds: BTreeMap<String, String>,
}

impl Found<'_> {
    fn note(&mut self, kind: String) {
        self.kinds
            .entry(kind)
            .or_insert_with(|| self.file.to_owned());
    }
}

impl<'ast> Visit<'ast> for Found<'_> {
    fn visit_item(&mut self, item: &'ast syn::Item) {
        let attributes = match item {
            syn::Item::Mod(item) => &item.attrs,
            syn::Item::Fn(item) => &item.attrs,
            syn::Item::Impl(item) => &item.attrs,
            _ => &Vec::new(),
        };
        if left_out(attributes) {
            return;
        }
        self.note(kind(item));
        if let syn::Item::Fn(function) = item {
            let sig = &function.sig;
            for (is, name) in [
                (sig.constness.is_some(), "const fn"),
                (matches!(sig.safety, syn::Safety::Unsafe(_)), "unsafe fn"),
                (sig.abi.is_some(), "extern fn"),
            ] {
                if is {
                    self.note(name.to_owned());
                }
            }
        }
        visit::visit_item(self, item);
    }
    fn visit_impl_item(&mut self, item: &'ast syn::ImplItem) {
        self.note(kind(item));
        visit::visit_impl_item(self, item);
    }
    fn visit_trait_item(&mut self, item: &'ast syn::TraitItem) {
        self.note(kind(item));
        visit::visit_trait_item(self, item);
    }
    fn visit_expr(&mut self, expr: &'ast syn::Expr) {
        self.note(kind(expr));
        match expr {
            syn::Expr::Binary(binary) => self.note(kind(&binary.op)),
            syn::Expr::Unary(unary) => self.note(kind(&unary.op)),
            syn::Expr::Lit(literal) => self.note(kind(&literal.lit)),
            syn::Expr::Range(range) => self.note(kind(&range.limits)),
            syn::Expr::Reference(reference) if reference.mutability.is_some() => {
                self.note("Expr::Reference mut".to_owned());
            }
            _ => {}
        }
        visit::visit_expr(self, expr);
    }
    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        let name = mac.path.segments.last().map(|s| s.ident.to_string());
        self.note(format!("macro {}", name.unwrap_or_default()));
        // What a macro is given is looked into where it reads as
        // expressions, or as what `matches!` takes.
        let list = Punctuated::<syn::Expr, syn::Token![,]>::parse_terminated;
        if let Ok((value, pattern, guard)) = mac.parse_body_with(matched) {
            self.visit_expr(&value);
            self.visit_pat(&pattern);
            guard.iter().for_each(|guard| self.visit_expr(guard));
        } else if let Ok(arguments) = mac.parse_body_with(list) {
            arguments
                .iter()
                .for_each(|argument| self.visit_expr(argument));
        }
    }
    fn visit_pat(&mut self, pat: &'ast syn::Pat) {
        self.note(kind(pat));
        visit::visit_pat(self, pat);
    }
    fn visit_type(&mut self, ty: &'ast syn::Type) {
        self.note(kind(ty));
        if let syn::Type::Path(path) = ty
            && let Some(name) = path.path.get_ident()
            && name
                .to_string()
                .chars()
                .all(|c| c.is_lowercase() || c.is_numeric())
        {
            self.note(format!("type {name}"));
        }
        visit::visit_type(self, ty);
    }
    fn visit_generic_param(&mut self, param: &'ast syn::GenericParam) {
        self.note(kind(param));
        visit::visit_generic_param(self, param);
    }
    fn visit_where_clause(&mut self, clause: &'ast syn::WhereClause) {
        self.note("where clause".to_owned());
        visit::visit_where_clause(self, clause);
    }
    fn visit_local(&mut self, local: &'ast syn::Local) {
        let diverges = local
            .init
            .as_ref()
            .is_some_and(|init| init.diverge.is_some());
        if diverges {
            self.note("let else".to_owned());
        }
        visit::visit_local(self, local);
    }
    fn visit_label(&mut self, label: &'ast syn::Label) {
        self.note("label".to_owned());
        visit::visit_label(self, label);
    }
    fn visit_attribute(&mut self, attribute: &'ast syn::Attribute) {
        let name = attribute
            .path()
            .segments
            .last()
            .map(|s| s.ident.to_string());
        let name = name.unwrap_or_default();
        if name == "derive" {
            let list = Punctuated::<syn::Path, syn::Token![,]>::parse_terminated;
            for path in attribute.parse_args_with(list).into_iter().flatten() {
                let name = path.segments.last().map(|s| s.ident.to_string());
                self.note(format!("derive {}", name.unwrap_or_default()));
            }
        } else if name != "doc" {
            self.note(format!("attribute {name}"));
        }
    }
}

/// Kinds of syntax in the shipped code that have no test of their own,
/// each with the reason.
const ELSEWHERE: &[(&str, &str)] = &[
    ("Expr::Unsafe", UNSAFE),
    ("unsafe fn", UNSAFE),
    ("extern fn", UNSAFE),
    ("Item::ForeignMod", UNSAFE),
    ("attribute unsafe", UNSAFE),
    ("macro asm", UNSAFE),
    ("macro global_asm", UNSAFE),
    ("macro naked_asm", UNSAFE),
    ("attribute no_main", START),
    ("attribute panic_handler", START),
    ("macro panic", START),
    ("Item::Mod", NAMES),
    ("Item::Use", NAMES),
    ("attribute no_std", NAMES),
    ("attribute cfg", NAMES),
    ("attribute cfg_attr", NAMES),
    ("macro cfg", NAMES),
    ("macro concat", NAMES),
    ("macro env", NAMES),
    ("macro include", NAMES),
    ("attribute macro_export", NAMES),
    ("attribute allow", LINTS),
    ("attribute expect", LINTS),
    ("attribute forbid", LINTS),
    ("attribute must_use", LINTS),
    (
        "derive Debug",
        "what it writes is used by tests on the development machine only: no device formats text",
    ),
    ("macro scenario", OURS),
    ("macro task", OURS),
    ("macro with_registers", OURS),
];
const UNSAFE: &str = "unsafe code and assembly of the shell, which a test without unsafe code cannot contain: the scenarios run it on every board, and Miri and Kani check it";
const START: &str = "how a program without an operating system starts and stops: every scenario on every board shows it";
const NAMES: &str = "decides which code is built and what a name means, not what code does: a fault shows when the systems are built, or in every scenario";
const LINTS: &str = "an instruction for the compiler's warnings: it changes no code";
const OURS: &str =
    "a macro of DeRTOS: what it expands to is in every system that the scenarios run";

/// The kinds of syntax in a piece of code.
fn kinds_of(visit: impl FnOnce(&mut Found)) -> BTreeMap<String, String> {
    let mut found = Found {
        file: "",
        kinds: BTreeMap::new(),
    };
    visit(&mut found);
    found.kinds
}

// TESTS: REQ-PORT-001
/// Checks that every kind of syntax in the shipped code has a test that
/// contains it and passes here, or a reason why it has none.
pub fn check() -> Result {
    let mut kinds = BTreeMap::new();
    for krate in SHIPPED {
        let mut sources = Vec::new();
        files(&root().join(krate), &[".rs"], &mut sources)?;
        // Build scripts run on the development machine.
        sources.retain(|source| !source.ends_with("build.rs") && !source.ends_with("layout.rs"));
        sources.sort();
        for source in sources {
            let file = source.strip_prefix(root())?.display().to_string();
            let syntax = syn::parse_file(&fs::read_to_string(&source)?)?;
            let mut found = Found { file: &file, kinds };
            found.visit_file(&syntax);
            kinds = found.kinds;
        }
    }
    let tests = fs::read_to_string(root().join("crates/dertos-constructs/src/lib.rs"))?;
    let tests = syn::parse_file(&tests)?;
    let mut problems = Vec::new();
    for (kind, file) in &kinds {
        let tested = TESTS.iter().any(|test| test.kind == kind);
        let elsewhere = ELSEWHERE.iter().any(|(other, _)| other == kind);
        if tested == elsewhere {
            problems.push(format!(
                "{kind} (as in {file}) has {}",
                if tested {
                    "a test and a reason for none"
                } else {
                    "no test"
                }
            ));
        }
    }
    for kind in TESTS
        .iter()
        .map(|test| test.kind)
        .chain(ELSEWHERE.iter().map(|(kind, _)| *kind))
    {
        if !kinds.contains_key(kind) {
            problems.push(format!("{kind} is not in the shipped code any more"));
        }
    }
    for test in TESTS {
        let function = tests.items.iter().find_map(|item| match item {
            syn::Item::Fn(function) if function.sig.ident == test.name => Some(function),
            _ => None,
        });
        let contains = function.is_some_and(|function| {
            kinds_of(|found| found.visit_item_fn(function)).contains_key(test.kind)
                || test.kind == "Item::Fn"
        });
        if !contains {
            problems.push(format!(
                "the test {} does not contain {}",
                test.name, test.kind
            ));
        } else if !(test.run)() {
            problems.push(format!("the test {} fails", test.name));
        }
    }
    problems.dedup();
    if !problems.is_empty() {
        return Err(format!("constructs of the language:\n  {}", problems.join("\n  ")).into());
    }
    let mut report = String::from(
        "| Kind of syntax | First found in | Section of the FLS | Test |\n|---|---|---|---|\n",
    );
    for (kind, file) in &kinds {
        let test = TESTS.iter().find(|test| test.kind == kind);
        let (section, name) = test.map_or(("", "none"), |test| (test.section, test.name));
        writeln!(report, "| `{kind}` | `{file}` | {section} | `{name}` |")?;
    }
    let out = root().join("target/constructs.md");
    fs::write(&out, report)?;
    println!(
        "{} kinds of syntax in the shipped code: {} have a test that contains them and passes, {} have a reason for none ({})",
        kinds.len(),
        TESTS.len(),
        ELSEWHERE.len(),
        out.strip_prefix(root())?.display()
    );
    Ok(())
}
