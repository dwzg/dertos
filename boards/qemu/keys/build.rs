//! Tells the library where the machine keeps its key, and which key the
//! boards of this repository are given.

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
    let out = PathBuf::from(env::var_os("OUT_DIR").expect("cargo sets OUT_DIR"));
    println!("cargo:rerun-if-changed=../layout.rs");

    let mut constants = format!(
        "/// The key that the boards of this repository are given. It is no\n\
         /// secret, and no product's.\n\
         pub const TEST: [u8; 32] = {:?};\n",
        layout::TEST_KEY,
    );
    // The page is somewhere only on a board; the tests on the development
    // machine compute tags and read no page.
    if env::var("CARGO_CFG_TARGET_OS").is_ok_and(|os| os == "none") {
        constants += &format!(
            "\n/// Where the page of the key is.\nconst BASE: usize = {:#x};\n",
            layout::board().key()
        );
    }
    fs::write(out.join("keys.rs"), constants).expect("the constants can be written");
}
