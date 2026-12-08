//! Leaving a first stage for the program that it has checked.

core::arch::global_asm!(
    r#"
    .syntax unified

    .section .text.dertos_enter, "ax", %progbits
    .global dertos_enter
    .type dertos_enter, %function
    .thumb_func
dertos_enter:
    @ r0 = where the vector table of the program is.
    ldr r1, =0xE000ED08         @ vector table offset register
    str r0, [r1]
    ldr r1, [r0]                @ the first word of the table: its stack
    mov sp, r1
    ldr r1, [r0, #4]            @ the second: where it starts
    bx r1
"#
);

unsafe extern "C" {
    fn dertos_enter(table: u32) -> !;
}

/// Leaves this program for the one whose vector table is at `table`: the
/// processor takes its traps from that table from now on, and the program
/// starts as after a reset, on its own stack.
///
/// # Safety
///
/// A program is linked at `table`, with its vector table first, and is
/// meant to start after a reset. Nothing of this program is used again.
pub unsafe fn enter(table: u32) -> ! {
    // SAFETY: by the contract of this function there is a program at
    // `table`. The assembly above reads its table and does not return.
    unsafe { dertos_enter(table) }
}
