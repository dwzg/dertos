//! Task `background` of the scenario `schedule`: the least urgent task.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "Assembly, to have a known value in every register"
)]

use core::arch::asm;

use dertos_qemu_tasks::survived;
use dertos_user::stop;

dertos_user::task!(main);

// TESTS: REQ-CTX-001
/// Computes for longer than the other two tasks take to finish, so they
/// preempt it at each of their wake-ups, with a value of its own in every
/// register. If a preemption has changed one of them, the task sleeps
/// before it stops, which shows up in the output.
fn main() -> ! {
    if registers_kept() { stop() } else { survived() }
}

/// How often the loop below runs: six instructions each time, and the
/// emulator's clock counts a nanosecond for each instruction.
const ROUNDS: u32 = 20_000_000;

/// Puts a value into every register but the stack pointer, counts
/// [`ROUNDS`] down in two of them, and says whether every register then
/// holds what it should.
#[cfg(target_arch = "arm")]
fn registers_kept() -> bool {
    /// The registers that hold their own number: all but the two counters,
    /// the stack pointer, the link register and the program counter.
    macro_rules! with_registers {
        ($($n:literal)*) => {{
            let kept: u32;
            // SAFETY: the registers that the caller relies on are saved on
            // the stack and restored; the others are declared as changed.
            unsafe {
                asm!(
                    "push {{r4-r11, lr}}",
                    "mov r1, r0",
                    $(concat!("mov r", $n, ", #", $n),)*
                    "mov lr, #14",
                    "1: subs r0, r0, #1",
                    "subs r1, r1, #1",
                    "cmp r0, r1",
                    "bne 2f",
                    "cmp r0, #0",
                    "bne 1b",
                    $(concat!("cmp r", $n, ", #", $n), "bne 2f",)*
                    "cmp lr, #14",
                    "bne 2f",
                    "movs r0, #1",
                    "b 3f",
                    "2: movs r0, #0",
                    "3: pop {{r4-r11, lr}}",
                    inout("r0") ROUNDS => kept,
                    out("r1") _, out("r2") _, out("r3") _, out("r12") _,
                );
            }
            kept == 1
        }};
    }
    with_registers!(2 3 4 5 6 7 8 9 10 11 12)
}

/// Puts a value into every register but the stack pointer, counts
/// [`ROUNDS`] down in two of them, and says whether every register then
/// holds what it should.
#[cfg(target_arch = "riscv32")]
fn registers_kept() -> bool {
    /// The registers that hold their own number: all but the stack pointer
    /// (x2) and the two counters (x5, x6).
    macro_rules! with_registers {
        ($($n:literal)*) => {{
            let kept: u32;
            // SAFETY: the registers that the caller relies on are saved on
            // the stack and restored; the others are declared as changed.
            unsafe {
                asm!(
                    "addi sp, sp, -64",
                    "sw x1, 0(sp)", "sw x3, 4(sp)", "sw x4, 8(sp)", "sw x8, 12(sp)",
                    "sw x9, 16(sp)", "sw x18, 20(sp)", "sw x19, 24(sp)", "sw x20, 28(sp)",
                    "sw x21, 32(sp)", "sw x22, 36(sp)", "sw x23, 40(sp)", "sw x24, 44(sp)",
                    "sw x25, 48(sp)", "sw x26, 52(sp)", "sw x27, 56(sp)",
                    "mv x5, x10",
                    "mv x6, x10",
                    $(concat!("li x", $n, ", ", $n),)*
                    "1: addi x5, x5, -1",
                    "addi x6, x6, -1",
                    "bne x5, x6, 2f",
                    "bnez x5, 1b",
                    $(concat!("li x6, ", $n), concat!("bne x", $n, ", x6, 2f"),)*
                    "li x10, 1",
                    "j 3f",
                    "2: li x10, 0",
                    "3: lw x1, 0(sp)", "lw x3, 4(sp)", "lw x4, 8(sp)", "lw x8, 12(sp)",
                    "lw x9, 16(sp)", "lw x18, 20(sp)", "lw x19, 24(sp)", "lw x20, 28(sp)",
                    "lw x21, 32(sp)", "lw x22, 36(sp)", "lw x23, 40(sp)", "lw x24, 44(sp)",
                    "lw x25, 48(sp)", "lw x26, 52(sp)", "lw x27, 56(sp)",
                    "addi sp, sp, 64",
                    inout("x10") ROUNDS => kept,
                    out("x5") _, out("x6") _, out("x7") _,
                    out("x11") _, out("x12") _, out("x13") _, out("x14") _,
                    out("x15") _, out("x16") _, out("x17") _,
                    out("x28") _, out("x29") _, out("x30") _, out("x31") _,
                );
            }
            kept == 1
        }};
    }
    with_registers!(1 3 4 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31)
}
