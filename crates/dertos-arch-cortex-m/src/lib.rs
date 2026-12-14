//! DeRTOS architecture shell for Arm Cortex-M.
//!
//! The shell executes the decisions of the verified core (`dertos-core`) on
//! real hardware. It is trusted rather than proven, so it is kept small and
//! is checked with the Kani model checker, Miri and tests on QEMU.
//!
//! Hardware register values are computed by pure functions (model-checked)
//! and written by separate, minimal unsafe code.

#![no_std]
#![allow(
    unsafe_code,
    reason = "This crate is where the unsafe code of the Cortex-M port lives. Every unsafe block states why it is sound"
)]

#[cfg(target_arch = "arm")]
pub mod first;
pub mod mpu;
pub mod nvic;
pub mod rtc;
pub mod settings;
pub mod systick;
pub mod trap;
