//! Leaving a first stage for the program that it has checked.

core::arch::global_asm!(
    r#"
    .section .text.dertos_enter, "ax", @progbits
    .global dertos_enter
dertos_enter:
    # a0 = where the program starts. It sets up its own stack and its own
    # trap handler.
    jr a0
"#
);

unsafe extern "C" {
    fn dertos_enter(start: u32) -> !;
}

/// Leaves this program for the one that starts at `start`, as after a
/// reset.
///
/// # Safety
///
/// A program is linked at `start` and is meant to start after a reset.
/// Nothing of this program is used again.
pub unsafe fn enter(start: u32) -> ! {
    // SAFETY: by the contract of this function there is a program at
    // `start`. The assembly above jumps to it and does not return.
    unsafe { dertos_enter(start) }
}
