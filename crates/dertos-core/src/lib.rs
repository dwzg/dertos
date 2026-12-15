//! DeRTOS kernel core.
//!
//! This crate is the kernel as a pure state machine. It never touches
//! hardware: the architecture shell hands it events and executes the
//! decisions it returns.
//!
//! Everything here is translated to Lean 4 by Aeneas and proven correct in
//! `proofs/`. To keep that possible the crate follows the verifiable Rust
//! subset in `docs/coding-standard.md`: safe code only, no dependencies, no
//! trait objects, no interior mutability, and `while` loops with a single
//! exit.

#![no_std]
#![forbid(unsafe_code)]
#![allow(
    clippy::arithmetic_side_effects,
    reason = "Plain arithmetic is allowed here, and only here: the Lean proofs show that it cannot overflow (REQ-KRN-001)"
)]

pub mod budget;
pub mod checksum;
pub mod config;
pub mod hmac;
pub mod idle;
pub mod kernel;
pub mod lms;
pub mod sched;
pub mod sha256;
pub mod task;
pub mod timer;
pub mod update;
