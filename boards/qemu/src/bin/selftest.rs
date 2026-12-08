//! Scenario: the compiled core against its reference model.
//!
//! Runs the enumeration of `dertos_model::exhaustive` on the target, the
//! comparisons of the validator, of the checksum and of SHA-256 with their
//! models, and the check of signatures that the model makes, and prints the
//! number of cases, or the function that disagrees. No task is started. This checks
//! what the compiler made of the proven code, on the processor it was made
//! for.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call"
)]

// Linked for the reset code and the panic handler.
use dertos_board_qemu as _;
use dertos_semihosting::{Console, exit};

// TESTS: REQ-PORT-001
// TESTS: REQ-IMG-001
// TESTS: REQ-SHA-001
// TESTS: REQ-LMS-001
// TESTS: REQ-UPD-001
// TESTS: REQ-UPD-002
// TESTS: REQ-UPD-003
// TESTS: REQ-UPD-004
#[unsafe(no_mangle)]
extern "C" fn dertos_init() {
    let kernel = dertos_model::exhaustive::check();
    let configurations = dertos_model::config::check().map(|(cases, _)| cases);
    let checksums = dertos_model::checksum::check();
    let hashes = dertos_model::sha256::check();
    let signatures = dertos_model::lms::check();
    let updates = dertos_model::update::check();
    let result = kernel
        .and_then(|cases| Ok(cases.saturating_add(configurations?)))
        .and_then(|cases| Ok(cases.saturating_add(checksums?)))
        .and_then(|cases| Ok(cases.saturating_add(hashes?)))
        .and_then(|cases| Ok(cases.saturating_add(signatures?)))
        .and_then(|cases| Ok(cases.saturating_add(updates?)));
    match result {
        Ok(cases) => Console
            .number(cases.into())
            .text(" cases agree with the model\n"),
        Err(function) => Console.text(function).text(" disagrees with the model\n"),
    };
    exit(result.is_ok())
}

/// No task runs, so any trap is a failure.
#[unsafe(no_mangle)]
extern "C" fn dertos_trap(_code: u32, _context: *mut u32) -> u32 {
    exit(false)
}
