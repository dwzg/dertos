//! DeRTOS architecture shell for RISC-V RV32.
//!
//! The kernel runs in machine mode and tasks run in user mode. Like the
//! Cortex-M shell, this crate only executes the decisions of the verified
//! core (`dertos-core`); it is trusted rather than proven, so it is kept
//! small and is checked with the Kani model checker, Miri and tests on QEMU.

#![no_std]
#![allow(
    unsafe_code,
    reason = "This crate is where the unsafe code of the RISC-V port lives. Every unsafe block states why it is sound"
)]

#[cfg(target_arch = "riscv32")]
pub mod clint;
#[cfg(target_arch = "riscv32")]
pub mod first;
pub mod plic;
pub mod pmp;
pub mod trap;
