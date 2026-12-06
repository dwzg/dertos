//! Scenario: the compiled core against its reference model.
//!
//! Runs the enumeration of `dertos_model::exhaustive` on the target and
//! prints the number of cases, or the function that disagrees. No task is
//! started. This checks what the compiler made of the proven code, on the
//! processor it was made for.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call"
)]

use core::fmt::Write;

// Linked for the reset code and the panic handler.
use dertos_board_qemu as _;
use dertos_semihosting::{Console, exit};

// TESTS: REQ-PORT-001
#[unsafe(no_mangle)]
extern "C" fn dertos_init() {
    let kernel = dertos_model::exhaustive::check();
    let configurations = dertos_model::config::check().map(|(cases, _)| cases);
    let result = kernel.and_then(|cases| Ok(cases.saturating_add(configurations?)));
    // Console output cannot fail.
    let _ = match result {
        Ok(cases) => writeln!(Console, "{cases} cases agree with the model"),
        Err(function) => writeln!(Console, "{function} disagrees with the model"),
    };
    exit(result.is_ok())
}

/// No task runs, so any trap is a failure.
#[unsafe(no_mangle)]
extern "C" fn dertos_trap(_code: u32, _context: *mut u32) -> *mut u32 {
    exit(false)
}
