//! Tells the library where the machine has the words, the list that was
//! received and the place for the list of the second system.

#![allow(
    clippy::expect_used,
    clippy::panic,
    reason = "runs while building, not on the device; a failure stops the build with a message"
)]

use std::path::PathBuf;
use std::{env, fs};

#[path = "../layout.rs"]
#[allow(
    dead_code,
    reason = "shared with the build scripts that lay systems out"
)]
mod layout;

fn main() {
    let board = layout::board();
    let out = PathBuf::from(env::var_os("OUT_DIR").expect("cargo sets OUT_DIR"));
    println!("cargo:rerun-if-changed=../layout.rs");

    println!("cargo:rustc-check-cfg=cfg(nucleo)");
    if board.name == "nucleo-u575" {
        println!("cargo:rustc-cfg=nucleo");
    }
    let (kept, size) = board.kept();
    let constants = format!(
        "/// Where the words are.\n\
         const WORDS: usize = {:#x};\n\
         /// Where the number of this start is, or zero if nowhere.\n\
         const START: usize = {:#x};\n\
         /// Where the list of the system that was received is, with its\n\
         /// signature.\n\
         const STAGED: usize = {:#x};\n\
         /// Where the first stage looks for the list of the system in the\n\
         /// second place.\n\
         const LIST: usize = {:#x};\n\
         /// The bytes of a page, all of which are copied when a list is\n\
         /// installed: more than a list and its signature take.\n\
         const PAGE: usize = {:#x};\n\
         /// Where the first stage keeps its own words: two pages of\n\
         /// `KEPT_PAGE` bytes.\n\
         const KEPT: usize = {kept:#x};\n\
         const KEPT_PAGE: usize = {:#x};\n",
        board.words(),
        board.start(),
        board.staged(),
        board.list(1).0,
        board.staged().saturating_sub(board.head(1).0),
        size / 2,
    );
    fs::write(out.join("update.rs"), constants).expect("the constants can be written");
}
