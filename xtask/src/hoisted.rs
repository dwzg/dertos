//! The search for a fault of the pinned compiler's code generator.
//!
//! LLVM 23.1.5 makes wrong code for RV32 of some multiplications wider
//! than 32 bits by a constant, after its pass "constant hoisting" has moved
//! the constant out of its place (`docs/verification/compiler.md` has the
//! case and how it was found). The cause is not known here, so the search
//! is for the form that the fault was seen in, taken wide: any such
//! multiplication by a constant that the pass moves. It asks the code
//! generator itself, which prints the code after that pass.

use crate::{BOARDS, Result, build_board, each, files, llvm_tool, path_str, root};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The smallest program found that the fault shows on: the search must
/// find the multiplication here, or it finds nothing anywhere.
const CASE: &str = "\
target datalayout = \"e-m:e-p:32:32-i64:64-n32-S128\"
target triple = \"riscv32\"
define i64 @f(ptr %p) \"target-features\"=\"+m,+a,+c\" {
start:
  %a = load i64, ptr %p, align 8
  %m = mul i64 %a, 9223372036854777856
  %c = icmp eq i64 %m, 511
  br i1 %c, label %other, label %exit
other:
  %q = getelementptr inbounds nuw i8, ptr %p, i32 8
  %b = load i64, ptr %q, align 8
  %m2 = mul i64 %b, 9223372036854777856
  br label %exit
exit:
  %r = phi i64 [ %m, %start ], [ %m2, %other ]
  ret i64 %r
}
";

/// How many multiplications wider than 32 bits by a constant that constant
/// hoisting moved out `llc` finds in the file of LLVM's code.
fn multiplications(llc: &str, file: &Path) -> Result<usize> {
    // The level of the code generator is the one of the build's `s`.
    let args = ["-O2", "-o", "/dev/null", "-print-after=consthoist"];
    let output = Command::new(llc).args(args).arg(file).output()?;
    let printed = String::from_utf8_lossy(&output.stderr);
    if !output.status.success() {
        return Err(format!("llc does not take {}: {printed}", file.display()).into());
    }
    let wide = |line: &&str| {
        let mut words = line.split_whitespace().skip_while(|word| *word != "mul");
        let width = words.find_map(|word| word.strip_prefix('i')?.parse::<u32>().ok());
        line.contains("%const") && width.is_some_and(|width| width > 32)
    };
    Ok(printed.lines().filter(wide).count())
}

/// The files of LLVM's code below `dir`, of each name the one written
/// last: an earlier build of a program leaves its file behind.
pub fn newest(dir: &Path) -> Result<Vec<PathBuf>> {
    let mut all = Vec::new();
    files(dir, &[".ll"], &mut all)?;
    let mut latest = BTreeMap::new();
    for file in all {
        let stem = file.file_stem().and_then(|stem| stem.to_str());
        let stem = stem.unwrap_or_default();
        // A library's file has the mark of its build after its name.
        let mark = |mark: &str| mark.len() == 16 && mark.chars().all(|c| c.is_ascii_hexdigit());
        let name = stem.rsplit_once('-').filter(|(_, last)| mark(last));
        let name = name.map_or(stem, |(name, _)| name).to_owned();
        let written = fs::metadata(&file)?.modified()?;
        let earlier = latest.get(&name).is_some_and(|(at, _)| *at >= written);
        if !earlier {
            latest.insert(name, (written, file));
        }
    }
    Ok(latest.into_values().map(|(_, file)| file).collect())
}

/// Builds the programs for the RISC-V board, which writes LLVM's code of
/// each beside it, and fails if one has such a multiplication.
pub fn check() -> Result {
    let llc = llvm_tool("llc")?;
    let out = root().join("target/hoisted");
    fs::create_dir_all(&out)?;
    let case = out.join("case.ll");
    fs::write(&case, CASE)?;
    if multiplications(&llc, &case)? == 0 {
        return Err("the search does not find the multiplication in its own case".into());
    }
    let mut boards = BOARDS.iter();
    let board = boards.find(|board| board.target.starts_with("riscv32"));
    let board = board.ok_or("no board is a RISC-V one")?;
    build_board(board)?;
    let programs = newest(&board.release())?;
    if programs.is_empty() {
        return Err("the build wrote no file of LLVM's code".into());
    }
    let counts = each(&programs, |_, file| multiplications(&llc, file))?;
    let found = programs.iter().zip(counts).filter(|(_, count)| *count > 0);
    let found: Vec<_> = found
        .map(|(file, _)| path_str(file))
        .collect::<Result<_>>()?;
    if found.is_empty() {
        println!(
            "none of the {} programs and libraries for {} has a multiplication that the code \
             generator gets wrong",
            programs.len(),
            board.target
        );
        Ok(())
    } else {
        Err(format!(
            "a multiplication wider than 32 bits by a constant that the code generator for \
             RISC-V may get wrong (docs/verification/compiler.md), in {}",
            found.join(", ")
        )
        .into())
    }
}
