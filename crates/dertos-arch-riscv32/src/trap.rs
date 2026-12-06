//! Boot, trap entry and exit, and the layout of a saved task context.
//!
//! Tasks run in user mode. The kernel runs in machine mode on its own stack
//! with interrupts off, so it never nests. When no task is runnable the
//! processor waits in the idle loop, in machine mode with interrupts on.
//!
//! A saved context is thirty-two words on the task's own stack: registers x1
//! and x3-x31, each at the position of its number minus one, and the program
//! counter in the last word. The position of x2, the stack pointer, is
//! unused: the stack pointer is the address just above the context.
//!
//! The `mscratch` register tells the trap handler where it came from: it
//! holds the kernel's stack pointer while a task or the idle loop runs, and
//! zero while the kernel runs.

use dertos_kernel::Cause;

/// The number of words in a saved context.
pub const CONTEXT_WORDS: usize = 32;

// Positions of registers within a saved context.
const RA: usize = 0;
const A0: usize = 9;
const A1: usize = 10;
const A2: usize = 11;
const PC: usize = 31;

/// A return address at which nothing can be executed, so a task that
/// returns from its entry function is stopped as faulted instead of running
/// into arbitrary code.
const FAULT_ON_RETURN: u32 = 0;

/// The `mcause` values the kernel distinguishes; all others are faults.
const MCAUSE_SYSCALL: u32 = 8;
const MCAUSE_TIMER: u32 = 0x8000_0007;

/// Writes the initial context of a task that starts at `entry` to the top of
/// `stack`, and returns the stack pointer to resume the task with.
///
/// Returns `None` if the stack is too small for a context, or does not end
/// at a multiple of sixteen bytes, as the RISC-V procedure call standard
/// requires.
pub fn init_stack(stack: &mut [u32], entry: extern "C" fn() -> !) -> Option<usize> {
    if !stack.as_ptr_range().end.addr().is_multiple_of(16) {
        return None;
    }
    let context = stack.last_chunk_mut::<CONTEXT_WORDS>()?;
    *context = [0; CONTEXT_WORDS];
    context[RA] = FAULT_ON_RETURN;
    // Addresses fit in 32 bits on this architecture.
    context[PC] = entry as usize as u32;
    Some(context.as_ptr() as usize)
}

/// Decodes a trap into the kernel's terms.
///
/// `mcause` is the trap cause the processor reported. `context` points to
/// the saved context of the interrupted task, or is null if no task was
/// running. A system call passes its number in a0 and its 64-bit argument in
/// a1 (low half) and a2 (high half).
///
/// # Safety
///
/// If `context` is not null it must point to [`CONTEXT_WORDS`] readable
/// words.
// IMPLEMENTS: REQ-SHL-001
// IMPLEMENTS: REQ-FLT-002
pub unsafe fn cause(mcause: u32, context: *const u32) -> Cause {
    match mcause {
        MCAUSE_SYSCALL if !context.is_null() => {
            // SAFETY: the caller guarantees that `context` points to a saved
            // context, which contains these registers.
            let (number, low, high) =
                unsafe { (*context.add(A0), *context.add(A1), *context.add(A2)) };
            Cause::Syscall {
                number,
                argument: u64::from(high) << 32 | u64::from(low),
            }
        }
        MCAUSE_TIMER => Cause::Timer,
        _ => Cause::Fault,
    }
}

// The reset handler and the trap handler.
//
// The board must provide:
//   __stack_top, __sbss, __ebss, __sdata, __edata, __sidata   (linker script)
//   dertos_init()                 called once from reset, to set up the kernel
//   dertos_trap(mcause, context)  called on every trap; returns the context
//                                 to resume, or null to idle
#[cfg(target_arch = "riscv32")]
core::arch::global_asm!(
    r#"
    .section .text.dertos_reset, "ax", @progbits
    .global dertos_reset
dertos_reset:
    la sp, __stack_top
    la t0, dertos_trap_entry
    csrw mtvec, t0
    # Zero .bss.
    la t0, __sbss
    la t1, __ebss
1:  bgeu t0, t1, 2f
    sw zero, 0(t0)
    addi t0, t0, 4
    j 1b
    # Copy .data from flash.
2:  la t0, __sdata
    la t1, __edata
    la t2, __sidata
3:  bgeu t0, t1, 4f
    lw t3, 0(t2)
    sw t3, 0(t0)
    addi t0, t0, 4
    addi t2, t2, 4
    j 3b
    # There is no isolation yet: one protection region lets user mode use
    # all memory (NAPOT over the whole address space; read, write, execute).
4:  li t0, -1
    csrw pmpaddr0, t0
    li t0, 0x1F
    csrw pmpcfg0, t0
    # Enable the machine timer interrupt. It is taken only in the idle loop
    # and in tasks, because the kernel itself runs with interrupts off.
    li t0, 0x80
    csrw mie, t0
    call dertos_init
    # Enter the kernel for the first time, as if the timer had fired.
    li a0, 0x80000007
    li a1, 0
    j dispatch

    .section .text.dertos_trap_entry, "ax", @progbits
    .balign 4
dertos_trap_entry:
    # A trap taken while the kernel runs (mscratch is zero) is a failure of
    # the kernel itself. Stop: nothing that follows could be trusted.
    csrrw sp, mscratch, sp
    beqz sp, kernel_failure

    # sp is now the kernel's stack pointer. Keep the interrupted t0 below it
    # and find out whether a task was running (previous privilege: user).
    sw t0, -4(sp)
    csrr t0, mstatus
    srli t0, t0, 11
    andi t0, t0, 3
    bnez t0, from_idle

    # Save the context on the task's stack, whose pointer is in mscratch.
    csrrw t0, mscratch, zero
    addi t0, t0, -128
    sw x1, 0(t0)
    sw x3, 8(t0)
    sw x4, 12(t0)
    sw x6, 20(t0)
    sw x7, 24(t0)
    sw x8, 28(t0)
    sw x9, 32(t0)
    sw x10, 36(t0)
    sw x11, 40(t0)
    sw x12, 44(t0)
    sw x13, 48(t0)
    sw x14, 52(t0)
    sw x15, 56(t0)
    sw x16, 60(t0)
    sw x17, 64(t0)
    sw x18, 68(t0)
    sw x19, 72(t0)
    sw x20, 76(t0)
    sw x21, 80(t0)
    sw x22, 84(t0)
    sw x23, 88(t0)
    sw x24, 92(t0)
    sw x25, 96(t0)
    sw x26, 100(t0)
    sw x27, 104(t0)
    sw x28, 108(t0)
    sw x29, 112(t0)
    sw x30, 116(t0)
    sw x31, 120(t0)
    lw t1, -4(sp)
    sw t1, 16(t0)               # the interrupted t0 (x5)
    csrr t1, mepc
    sw t1, 124(t0)
    mv a1, t0
    csrr a0, mcause
    # A system call resumes after its ecall instruction.
    li t1, 8
    bne a0, t1, dispatch
    lw t1, 124(a1)
    addi t1, t1, 4
    sw t1, 124(a1)
    j dispatch

    # The idle loop was interrupted. It has no state worth saving.
from_idle:
    csrw mscratch, zero
    csrr a0, mcause
    li a1, 0

    # a0 = mcause, a1 = context or 0, sp = top of the kernel stack.
dispatch:
    call dertos_trap            # (mcause, context) -> context to resume, or 0
    csrw mscratch, sp
    beqz a0, idle

    # Resume a task: user mode. Machine interrupts are always on there,
    # whatever the interrupt enable bits say.
    lw t0, 124(a0)
    csrw mepc, t0
    li t0, 0x1800
    csrc mstatus, t0            # previous privilege: user
    lw x1, 0(a0)
    lw x3, 8(a0)
    lw x4, 12(a0)
    lw x5, 16(a0)
    lw x6, 20(a0)
    lw x7, 24(a0)
    lw x8, 28(a0)
    lw x9, 32(a0)
    lw x11, 40(a0)
    lw x12, 44(a0)
    lw x13, 48(a0)
    lw x14, 52(a0)
    lw x15, 56(a0)
    lw x16, 60(a0)
    lw x17, 64(a0)
    lw x18, 68(a0)
    lw x19, 72(a0)
    lw x20, 76(a0)
    lw x21, 80(a0)
    lw x22, 84(a0)
    lw x23, 88(a0)
    lw x24, 92(a0)
    lw x25, 96(a0)
    lw x26, 100(a0)
    lw x27, 104(a0)
    lw x28, 108(a0)
    lw x29, 112(a0)
    lw x30, 116(a0)
    lw x31, 120(a0)
    addi sp, a0, 128
    lw a0, 36(a0)
    mret

    # Idle: machine mode, interrupts on, on the kernel stack.
idle:
    la t0, idle_loop
    csrw mepc, t0
    li t0, 0x1880
    csrs mstatus, t0            # previous privilege: machine; interrupts on
    mret
idle_loop:
    wfi
    j idle_loop

kernel_failure:
    j kernel_failure
"#
);

#[cfg(test)]
mod tests {
    use super::*;

    extern "C" fn entry() -> ! {
        unreachable!("the tests never start a task")
    }

    #[repr(align(16))]
    struct Stack([u32; 64]);

    // TESTS: REQ-SHL-001
    #[test]
    fn initial_context_sits_at_the_top_of_the_stack() {
        let mut stack = Stack([0xAAAA_AAAA; 64]);
        let base = stack.0.as_ptr() as usize;
        let entry: extern "C" fn() -> ! = entry;
        let stack_pointer = init_stack(&mut stack.0, entry).unwrap();

        assert_eq!(stack_pointer, base + (64 - CONTEXT_WORDS) * 4);
        assert_eq!(stack_pointer % 16, 0);
        assert_eq!(stack.0[31], 0xAAAA_AAAA);
        assert_eq!(stack.0[32 + RA], FAULT_ON_RETURN);
        assert_eq!(stack.0[32 + PC], entry as usize as u32);
    }

    // TESTS: REQ-SHL-001
    #[test]
    fn a_stack_that_cannot_hold_a_context_is_refused() {
        let entry: extern "C" fn() -> ! = entry;
        let mut stack = Stack([0; 64]);
        // One word too small, and just large enough.
        let small = 64 - CONTEXT_WORDS + 1;
        assert_eq!(init_stack(&mut stack.0[small..], entry), None);
        assert!(init_stack(&mut stack.0[small - 1..], entry).is_some());
        // Not ending where a stack may end.
        assert_eq!(init_stack(&mut stack.0[..63], entry), None);
        assert_eq!(init_stack(&mut stack.0[..62], entry), None);
    }

    // TESTS: REQ-SHL-001
    #[test]
    fn system_call_registers_are_decoded() {
        let mut context = [0u32; CONTEXT_WORDS];
        context[A0] = 7;
        context[A1] = 0x89AB_CDEF;
        context[A2] = 0x0123_4567;
        // SAFETY: `context` is a full saved context.
        let cause = unsafe { cause(MCAUSE_SYSCALL, context.as_ptr()) };
        assert_eq!(
            cause,
            Cause::Syscall {
                number: 7,
                argument: 0x0123_4567_89AB_CDEF
            }
        );
    }

    // TESTS: REQ-SHL-001
    #[test]
    fn other_traps_are_decoded() {
        // SAFETY: a null context is allowed.
        unsafe {
            assert_eq!(cause(MCAUSE_TIMER, core::ptr::null()), Cause::Timer);
            assert_eq!(cause(2, core::ptr::null()), Cause::Fault);
            assert_eq!(cause(MCAUSE_SYSCALL, core::ptr::null()), Cause::Fault);
        }
    }
}
