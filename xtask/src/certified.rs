//! What the Arm programs use of Rust's library, compared with what
//! Ferrocene certifies (ADR 0033).
//!
//! Ferrocene certifies a part of `core` for use on a device, and lists
//! that part by name. `LIST` is that list for the release of Ferrocene
//! that `qualifiable` builds with (`FERROCENE_RUST`), from the branch of
//! that release in Ferrocene's open repository; the check fails if it is
//! the list of another. Names are compared with the generic arguments of
//! every name taken away. The check reads the names of every function in LLVM's code of
//! each program for the Arm boards, inlined or not, and fails on a
//! function of `core` that is not in the list and not among `EXCEPTIONS`.
//! It also fails on a function that the compiler adds by itself from
//! `compiler_builtins` other than those that copy, fill or compare memory:
//! no library of that crate is certified, and the copies cannot be avoided.
//!
//! The program `selftest` is left out: it carries the reference model and
//! the tests of the language's constructs, which do not ship.

use crate::{
    BOARDS, FERROCENE_RUST, Result, build_board, capture, each, llvm_tool, path_str, root,
};
use crate::{device::DEVICE, hoisted::newest};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

/// Ferrocene's list of the certified part of `core`, one name a line.
const LIST: &str = "xtask/ferrocene-core.txt";

/// The branch of Ferrocene's repository for the release made from
/// `FERROCENE_RUST`: `release/` and the first two of its numbers.
fn branch() -> String {
    let mut numbers = FERROCENE_RUST.split('.');
    let major = numbers.next().unwrap_or_default();
    let minor = numbers.next().unwrap_or_default();
    format!("release/{major}.{minor}")
}

/// Where that branch keeps the list.
fn source() -> String {
    let branch = branch();
    format!("https://github.com/ferrocene/ferrocene/blob/{branch}/ferrocene/doc/symbol-report.csv")
}

/// Functions of `core` that are not in the list and are used all the same,
/// with the reason.
const EXCEPTIONS: &[(&str, &str)] = &[
    (
        "core::hint::spin_loop",
        "the instruction `yield`, which the user of Ferrocene verifies in any case",
    ),
    (
        "core::core_arch::arm_shared::hints::__yield",
        "the instruction `yield` itself",
    ),
];

/// The programs that are not checked: they do not ship.
const LEFT_OUT: &[&str] = &["selftest"];

/// `cargo xtask certified [board]`: checks the programs of every Arm
/// board, or of the one named.
pub fn check(name: Option<&str>) -> Result {
    let text = fs::read_to_string(root().join(LIST))?;
    let first = text.lines().next().unwrap_or_default();
    if !first.contains(&source()) {
        let rust = FERROCENE_RUST;
        return Err(format!("{LIST} is not the list of Ferrocene's release of Rust {rust}").into());
    }
    let list = List::new(text.lines().filter(|line| !line.starts_with('#')));
    if list.names.is_empty() {
        return Err(format!("{LIST} lists nothing").into());
    }
    let nm = llvm_tool("llvm-nm")?;
    let mut outside: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut count = 0_usize;
    let arm = BOARDS.iter().chain([&DEVICE]);
    let arm = arm.filter(|board| board.target.starts_with("thumb"));
    for board in arm.filter(|board| name.is_none_or(|name| board.name == name)) {
        build_board(board)?;
        let release = board.release();
        let programs = newest(&release)?;
        let programs: Vec<_> = programs
            .into_iter()
            .filter_map(|file| {
                let stem = file.file_stem()?.to_str()?.to_owned();
                let library = stem.contains('-');
                (!library && !LEFT_OUT.contains(&stem.as_str())).then_some((stem, file))
            })
            .collect();
        if programs.is_empty() {
            return Err(format!("the build for {} wrote no program's code", board.name).into());
        }
        count = count.saturating_add(programs.len());
        let found = each(&programs, |_, (stem, file)| {
            let mut found = used(&fs::read_to_string(file)?, &list);
            let program = release.join(stem.replace('_', "-"));
            let symbols = capture(&root(), &nm, &["--defined-only", "-j", path_str(&program)?])?;
            found.extend(
                symbols
                    .lines()
                    .filter(|symbol| added(symbol))
                    .map(str::to_owned),
            );
            Ok(found)
        })?;
        for ((stem, _), names) in programs.iter().zip(found) {
            for name in names {
                outside.entry(name).or_default().insert(stem.clone());
            }
        }
    }
    if count == 0 {
        return Err(format!("no Arm board is named {}", name.unwrap_or_default()).into());
    }
    if outside.is_empty() {
        println!(
            "the {count} programs for the Arm boards use of `core` only what Ferrocene certifies, \
             {} exceptions aside, and of `compiler_builtins` only what copies, fills or \
             compares memory",
            EXCEPTIONS.len()
        );
        return Ok(());
    }
    let lines: Vec<_> = outside
        .iter()
        .map(|(name, programs)| {
            let programs: Vec<_> = programs.iter().map(String::as_str).collect();
            format!("{name} (in {})", programs.join(", "))
        })
        .collect();
    Err(format!(
        "not certified by Ferrocene ({LIST}):\n       {}",
        lines.join("\n       ")
    )
    .into())
}

/// The functions of `core` in LLVM's code `ir` that are neither in `list`
/// nor among the exceptions.
fn used(ir: &str, list: &List) -> BTreeSet<String> {
    let mut found = BTreeSet::new();
    for piece in ir.split("linkageName: \"").skip(1) {
        let Some((mangled, _)) = piece.split_once('"') else {
            continue;
        };
        let name = normal(&format!("{:#}", rustc_demangle::demangle(mangled)));
        let excepted = EXCEPTIONS.iter().any(|(allowed, _)| *allowed == name);
        if of_core(&name) && !excepted && !list.has(&name) {
            found.insert(name);
        }
    }
    found
}

/// Whether `symbol`, defined in a linked program, is a function of
/// `compiler_builtins` that does not copy, fill or compare memory.
fn added(symbol: &str) -> bool {
    let name = format!("{:#}", rustc_demangle::demangle(symbol));
    let memory = ["mem", "__aeabi_mem", "compiler_builtins::mem::"];
    let builtin = [
        "compiler_builtins::",
        "__aeabi_",
        "__udiv",
        "__umod",
        "__div",
        "__mod",
        "__mul",
        "__ashl",
        "__ashr",
        "__lshr",
    ];
    builtin.iter().any(|start| name.starts_with(start))
        && !memory.iter().any(|start| name.starts_with(start))
}

/// The names of a list, and the traits whose methods it certifies for
/// every type.
struct List {
    names: BTreeSet<String>,
    for_all: BTreeSet<(String, String)>,
}

impl List {
    fn new<'a>(lines: impl Iterator<Item = &'a str>) -> Self {
        let names: BTreeSet<_> = lines.map(|line| normal(&impl_for(line.trim()))).collect();
        let mut for_all = BTreeSet::new();
        for name in &names {
            if let Some((ty, trait_, method)) = trait_method(name)
                && generic(ty)
            {
                for_all.insert((trait_.to_owned(), method.to_owned()));
            }
        }
        Self { names, for_all }
    }

    /// Whether `name` is certified: by itself, as a part of a certified
    /// function (a closure inside it), or as the method of a trait that is
    /// certified for every type.
    fn has(&self, name: &str) -> bool {
        let parts: Vec<_> = name.split("::").collect();
        let within = (2..parts.len()).any(|k| self.names.contains(&parts[..k].join("::")));
        // A method of a trait for every type, or one that the trait
        // provides itself.
        let for_all = trait_method(name).is_some_and(|(_, trait_, method)| {
            self.for_all
                .contains(&(trait_.to_owned(), method.to_owned()))
                || self.names.contains(&format!("{trait_}::{method}"))
        });
        self.names.contains(name) || within || for_all
    }
}

/// `<Type as Trait>::method` split into its parts.
fn trait_method(name: &str) -> Option<(&str, &str, &str)> {
    let (inner, method) = bracketed(name)?;
    let method = method.strip_prefix("::")?;
    let (ty, trait_) = inner.split_once(" as ")?;
    Some((ty, trait_, method))
}

/// Whether a type is a parameter, such as `T` or `&mut I`.
fn generic(ty: &str) -> bool {
    let ty = unreferenced(ty);
    let mut chars = ty.chars();
    chars.next().is_some_and(|c| c.is_ascii_uppercase())
        && ty.len() <= 3
        && chars.all(|c| c.is_ascii_alphanumeric())
}

/// A type without the references and pointers in front of it.
fn unreferenced(ty: &str) -> &str {
    let mut ty = ty;
    for front in ["&", "mut ", "*const ", "*mut ", "'_ "] {
        ty = ty.strip_prefix(front).unwrap_or(ty);
    }
    ty
}

/// Whether the function `name` is one of `core`: its path begins there,
/// or it is a method of a trait of `core` for a type of `core`.
fn of_core(name: &str) -> bool {
    match trait_method(name) {
        Some((ty, trait_, _)) => {
            let ty = unreferenced(ty);
            let primitive = ty.chars().next().is_some_and(|c| "[(!".contains(c))
                || PRIMITIVES.contains(&ty)
                || ty.starts_with("core::");
            trait_.starts_with("core::") && primitive
        }
        None => name.starts_with("core::"),
    }
}

/// The types that are part of the language.
const PRIMITIVES: &[&str] = &[
    "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize", "bool",
    "char", "str", "f32", "f64",
];

/// The part of `name` between a `<` at its start and the `>` that closes
/// it, and what follows.
fn bracketed(name: &str) -> Option<(&str, &str)> {
    let rest = name.strip_prefix('<')?;
    let mut depth = 0_usize;
    let mut previous = ' ';
    for (at, c) in rest.char_indices() {
        match c {
            '<' => depth = depth.saturating_add(1),
            '>' if previous != '-' => {
                if depth == 0 {
                    return Some((&rest[..at], &rest[at.saturating_add(1)..]));
                }
                depth = depth.saturating_sub(1);
            }
            _ => {}
        }
        previous = c;
    }
    None
}

/// Ferrocene's form `path::<impl Trait for Type>::method` as
/// `<Type as Trait>::method`, the form of a demangled name.
fn impl_for(line: &str) -> String {
    let Some((_, rest)) = line.split_once("::<impl ") else {
        return line.to_owned();
    };
    let whole = format!("<{rest}");
    let Some((inner, method)) = bracketed(&whole) else {
        return line.to_owned();
    };
    match inner
        .strip_prefix("impl ")
        .unwrap_or(inner)
        .split_once(" for ")
    {
        Some((trait_, ty)) => format!("<{ty} as {trait_}>{method}"),
        None => line.to_owned(),
    }
}

/// A name without generic arguments, closures and shims, with an inherent
/// method of a type of the language named by the module of `core` that
/// has it: the form in which a demangled name and a name of the list
/// compare.
fn normal(name: &str) -> String {
    let mut out = String::new();
    let mut dropping: Vec<bool> = Vec::new();
    let mut previous = ' ';
    for c in name.chars() {
        let inside = dropping.last().copied().unwrap_or(false);
        match c {
            '<' => {
                let after_name = previous.is_alphanumeric() || previous == '_' || previous == ':';
                let drop = inside || after_name;
                dropping.push(drop);
                if !drop {
                    out.push(c);
                }
            }
            '>' if previous != '-' && !dropping.is_empty() => {
                if dropping.pop() == Some(false) {
                    out.push(c);
                }
            }
            _ if !inside => out.push(c),
            _ => {}
        }
        previous = c;
    }
    // Closures and shims: `::{closure#0}`.
    while let Some(at) = out.find("::{") {
        let end = out[at..]
            .find('}')
            .map_or(out.len(), |end| at.saturating_add(end).saturating_add(1));
        out.replace_range(at..end, "");
    }
    let mut out = out.replace("::::", "::").replace("::>", ">");
    if let Some((inner, rest)) = bracketed(&out)
        && !inner.contains(" as ")
    {
        let module = if inner.starts_with('[') && array(inner) {
            "core::array".to_owned()
        } else if inner.starts_with('[') {
            "core::slice".to_owned()
        } else if inner.starts_with("*mut ") {
            "core::ptr::mut_ptr".to_owned()
        } else if inner.starts_with("*const ") {
            "core::ptr::const_ptr".to_owned()
        } else if ["bool", "char", "str", "f32", "f64"].contains(&inner) {
            format!("core::{inner}")
        } else if PRIMITIVES.contains(&inner) {
            "core::num".to_owned()
        } else {
            inner.to_owned()
        };
        out = format!("{module}{rest}");
    }
    out.trim_end_matches("::").to_owned()
}

/// Whether the type `[…]` is an array, `[T; N]`, and not a slice: a `;`
/// outside the brackets inside it.
fn array(ty: &str) -> bool {
    let inner = ty.strip_prefix('[').and_then(|ty| ty.strip_suffix(']'));
    let mut depth = 0_usize;
    inner.unwrap_or_default().chars().any(|c| {
        match c {
            '[' | '<' | '(' => depth = depth.saturating_add(1),
            ']' | '>' | ')' => depth = depth.saturating_sub(1),
            _ => {}
        }
        c == ';' && depth == 0
    })
}

/// `cargo xtask certified-list <file>`: writes `LIST` from a copy of the
/// file at `source()`, one name a line.
pub fn write_list(file: &Path) -> Result {
    let text = fs::read_to_string(file)?;
    let names: BTreeSet<_> = text
        .lines()
        .map(str::trim)
        .filter(|line| line.contains("core::"))
        .collect();
    if names.len() < 1000 {
        return Err(format!("{} lists only {} names", file.display(), names.len()).into());
    }
    let mut list = format!(
        "# The part of `core` that Ferrocene certifies, from {}\n\
         # (MIT OR Apache-2.0), written by `cargo xtask certified-list <file>`.\n",
        source()
    );
    for name in &names {
        list.push_str(name);
        list.push('\n');
    }
    fs::write(root().join(LIST), list)?;
    println!("{LIST}: {} names", names.len());
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_compare_without_their_generic_arguments() {
        let list = List::new(
            [
                "core::option::Option::<T>::is_some_and",
                "core::slice::<impl [T]>::get",
                "core::num::<impl u32>::wrapping_add",
                "core::iter::range::<impl core::iter::traits::iterator::Iterator for core::ops::range::Range<A>>::next",
                "<&mut I as core::iter::traits::iterator::Iterator>::next",
                "core::str::<impl str>::bytes",
                "core::iter::traits::iterator::Iterator::filter",
            ]
            .into_iter(),
        );
        for name in [
            "<core::option::Option<(u8, usize)>>::is_some_and",
            "<[dertos_core::task::Task]>::get",
            "<u32>::wrapping_add",
            "<core::ops::range::Range<usize> as core::iter::traits::iterator::Iterator>::next",
            "<&mut core::slice::iter::Iter<u8> as core::iter::traits::iterator::Iterator>::next",
            "<core::option::Option<u8>>::is_some_and::{closure#0}",
            "<str>::bytes",
            "<[[u8; 40]]>::get",
            "<core::slice::iter::Iter<u8> as core::iter::traits::iterator::Iterator>::filter",
        ] {
            let name = normal(name);
            assert!(of_core(&name), "{name}");
            assert!(list.has(&name), "{name}");
        }
        let flatten = normal(
            "<core::iter::adapters::flatten::Flatten<core::array::iter::IntoIter<core::option::Option<u64>, 2>> as core::iter::traits::iterator::Iterator>::min",
        );
        assert!(of_core(&flatten) && !list.has(&flatten));
        let ours = normal("<dertos_kernel::Kept as core::cmp::PartialEq>::eq");
        assert!(!of_core(&ours));
    }

    #[test]
    fn only_the_memory_functions_may_be_added() {
        assert!(!added("memcpy"));
        assert!(!added("__aeabi_memclr4"));
        assert!(added("__aeabi_uldivmod"));
        assert!(added("__udivmoddi4"));
        assert!(!added("dertos_trap"));
    }
}
