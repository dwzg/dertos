//! Scenario: a system with a task whose image is not the one that its
//! checksum was made for does not start.
//!
//! `cargo xtask` gives the image of `changed` the checksum of an image that
//! differs from it in one bit, which is what a bit that has changed in
//! flash looks like. The kernel finds that out before any task has run,
//! and halts. In every other scenario the kernel finds every image intact.
//! The task is the program `image-changed` in `tasks/`.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call"
)]

dertos_board_qemu::scenario!("image");
