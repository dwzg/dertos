//! Boot, trap entry and exit, and the registers of an interrupted task.
//!
//! Tasks run in user mode. The kernel runs in machine mode on its own stack
//! with interrupts off, so it never nests. When no task is runnable the
//! processor waits in the idle loop, in machine mode with interrupts on.
//!
//! The trap handler below saves every register of the interrupted task on
//! the kernel's stack as a [`Context`], which the kernel keeps in its own
//! memory. Nothing is ever written to a task's stack.
//!
//! The `mscratch` register tells the trap handler where it came from: it
//! holds the kernel's stack pointer while a task or the idle loop runs, and
//! zero while the kernel runs.

use core::ops::Range;

use dertos_kernel::Trap;

// Positions of registers within a context.
const RA: usize = 0;
const SP: usize = 1;
const A0: usize = 9;
const A1: usize = 10;
const A2: usize = 11;

/// A return address at which nothing can be executed, so a task that
/// returns from its entry function is stopped as faulted instead of running
/// into arbitrary code.
const FAULT_ON_RETURN: u32 = 0;

/// The `mcause` values the kernel distinguishes; all others are faults.
const MCAUSE_SYSCALL: u32 = 8;
const MCAUSE_TIMER: u32 = 0x8000_0007;

/// The registers of an interrupted task, in the layout that the trap handler
/// below saves and restores.
// IMPLEMENTS: REQ-CTX-001
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Context {
    /// x1-x31, each at the position of its number minus one.
    registers: [u32; 31],
    /// The program counter.
    pc: u32,
}

impl Context {
    /// Prepares a task that starts at `entry` on `stack`. On this
    /// architecture nothing is written to the stack.
    ///
    /// Returns `None` if the stack does not end at a multiple of sixteen
    /// bytes, as the RISC-V procedure call standard requires.
    pub fn new(stack: &mut [u32], entry: extern "C" fn() -> !) -> Option<Self> {
        let top = stack.as_ptr_range().end.addr();
        if !top.is_multiple_of(16) {
            return None;
        }
        let mut registers = [0; 31];
        registers[RA] = FAULT_ON_RETURN;
        // Addresses fit in 32 bits on this architecture.
        registers[SP] = top as u32;
        Some(Self {
            registers,
            pc: entry as usize as u32,
        })
    }

    /// The part of the task's stack that the kernel relies on: none of its
    /// content, only that the stack pointer is in it.
    pub fn stack(&self) -> Range<u64> {
        let stack_pointer = u64::from(self.registers[SP]);
        stack_pointer..stack_pointer
    }

    /// Reads the number and the argument of a system call. The number is in
    /// a0, and the 64-bit argument in a1 (low half) and a2 (high half).
    ///
    /// # Safety
    ///
    /// None on this architecture, where these registers are in the context
    /// itself. The function is unsafe because its counterpart on Cortex-M
    /// reads the task's stack, and a board is written for either.
    // IMPLEMENTS: REQ-SHL-001
    pub unsafe fn syscall(&self) -> (u32, u64) {
        let [number, low, high] = [A0, A1, A2].map(|register| self.registers[register]);
        (number, u64::from(high) << 32 | u64::from(low))
    }
}

/// Decodes the trap cause that the processor reported into the kernel's
/// terms.
// IMPLEMENTS: REQ-SHL-001
// IMPLEMENTS: REQ-FLT-002
pub fn decode(mcause: u32) -> Trap {
    match mcause {
        MCAUSE_SYSCALL => Trap::Syscall,
        MCAUSE_TIMER => Trap::Timer,
        _ => Trap::Fault,
    }
}

// The reset handler and the trap handler.
//
// The board must provide:
//   __stack_top, __sbss, __ebss, __sdata, __edata, __sidata   (linker script)
//   dertos_init()                 called once from reset, to set up the kernel
//   dertos_trap(mcause, context)  called on every trap with the `Context` of
//                                 what was interrupted; returns whether to
//                                 resume a task, whose context is then there
#[cfg(target_arch = "riscv32")]
core::arch::global_asm!(
    r#"
    .section .text.dertos_reset, "ax", @progbits
    .global dertos_reset
dertos_reset:
    la sp, __stack_top
    # The kernel runs: a trap from here on is its own failure.
    csrw mscratch, zero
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
    # Enter the kernel for the first time, as if the timer had interrupted
    # the idle loop.
    addi sp, sp, -128
    li a0, 0x80000007
    mv a1, sp
    j dispatch

    .section .text.dertos_trap_entry, "ax", @progbits
    .balign 4
dertos_trap_entry:
    # A trap taken while the kernel runs (mscratch is zero) is a failure of
    # the kernel itself. Stop: nothing that follows could be trusted.
    csrrw sp, mscratch, sp
    beqz sp, kernel_failure

    # sp is now the kernel's stack pointer, and mscratch holds the
    # interrupted one. Save every register as a `Context` on the kernel's
    # stack. If the idle loop was interrupted, the kernel ignores all of it.
    addi sp, sp, -128
    sw x1, 0(sp)
    sw x3, 8(sp)
    sw x4, 12(sp)
    sw x5, 16(sp)
    sw x6, 20(sp)
    sw x7, 24(sp)
    sw x8, 28(sp)
    sw x9, 32(sp)
    sw x10, 36(sp)
    sw x11, 40(sp)
    sw x12, 44(sp)
    sw x13, 48(sp)
    sw x14, 52(sp)
    sw x15, 56(sp)
    sw x16, 60(sp)
    sw x17, 64(sp)
    sw x18, 68(sp)
    sw x19, 72(sp)
    sw x20, 76(sp)
    sw x21, 80(sp)
    sw x22, 84(sp)
    sw x23, 88(sp)
    sw x24, 92(sp)
    sw x25, 96(sp)
    sw x26, 100(sp)
    sw x27, 104(sp)
    sw x28, 108(sp)
    sw x29, 112(sp)
    sw x30, 116(sp)
    sw x31, 120(sp)
    csrrw t0, mscratch, zero    # zero: the kernel runs
    sw t0, 4(sp)                # the interrupted stack pointer (x2)
    csrr t0, mepc
    csrr a0, mcause
    li t1, 8
    bne a0, t1, 1f
    addi t0, t0, 4              # a system call resumes after its ecall
1:  sw t0, 124(sp)
    mv a1, sp

    # a0 = mcause, a1 = sp = the context, at the top of the kernel's stack.
dispatch:
    call dertos_trap            # (mcause, context) -> whether to resume a task
    addi t0, sp, 128
    csrw mscratch, t0           # the kernel's stack pointer, for the next trap
    beqz a0, idle

    # Resume the task whose context is now there: user mode. Machine
    # interrupts are always on there, whatever the interrupt enable bits say.
    lw t0, 124(sp)
    csrw mepc, t0
    li t0, 0x1800
    csrc mstatus, t0            # previous privilege: user
    lw x1, 0(sp)
    lw x3, 8(sp)
    lw x4, 12(sp)
    lw x5, 16(sp)
    lw x6, 20(sp)
    lw x7, 24(sp)
    lw x8, 28(sp)
    lw x9, 32(sp)
    lw x10, 36(sp)
    lw x11, 40(sp)
    lw x12, 44(sp)
    lw x13, 48(sp)
    lw x14, 52(sp)
    lw x15, 56(sp)
    lw x16, 60(sp)
    lw x17, 64(sp)
    lw x18, 68(sp)
    lw x19, 72(sp)
    lw x20, 76(sp)
    lw x21, 80(sp)
    lw x22, 84(sp)
    lw x23, 88(sp)
    lw x24, 92(sp)
    lw x25, 96(sp)
    lw x26, 100(sp)
    lw x27, 104(sp)
    lw x28, 108(sp)
    lw x29, 112(sp)
    lw x30, 116(sp)
    lw x31, 120(sp)
    lw sp, 4(sp)
    mret

    # Idle: machine mode, interrupts on, on the kernel stack.
idle:
    addi sp, sp, 128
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
    // TESTS: REQ-CTX-001
    #[test]
    fn a_task_starts_at_the_top_of_its_stack_which_is_left_alone() {
        let mut stack = Stack([0xAAAA_AAAA; 64]);
        let top = stack.0.as_ptr_range().end.addr() as u32;
        let entry: extern "C" fn() -> ! = entry;
        let context = Context::new(&mut stack.0, entry).unwrap();

        assert_eq!(context.registers[SP], top);
        assert_eq!(context.registers[RA], FAULT_ON_RETURN);
        assert_eq!(context.pc, entry as usize as u32);
        assert_eq!(context.stack(), u64::from(top)..u64::from(top));
        assert_eq!(stack.0, [0xAAAA_AAAA; 64]);
    }

    // TESTS: REQ-SHL-001
    #[test]
    fn a_stack_that_ends_where_no_stack_may_end_is_refused() {
        let entry: extern "C" fn() -> ! = entry;
        let mut stack = Stack([0; 64]);
        assert_eq!(Context::new(&mut stack.0[..63], entry), None);
        assert_eq!(Context::new(&mut stack.0[..62], entry), None);
        assert!(Context::new(&mut stack.0[..60], entry).is_some());
    }

    // TESTS: REQ-SHL-001
    #[test]
    fn a_system_call_is_read_from_the_context() {
        let mut context = Context {
            registers: [0; 31],
            pc: 0,
        };
        context.registers[A0] = 7;
        context.registers[A1] = 0x89AB_CDEF;
        context.registers[A2] = 0x0123_4567;
        // SAFETY: there is nothing to guarantee.
        assert_eq!(unsafe { context.syscall() }, (7, 0x0123_4567_89AB_CDEF));
    }

    // TESTS: REQ-SHL-001
    #[test]
    fn traps_are_decoded() {
        assert_eq!(decode(MCAUSE_SYSCALL), Trap::Syscall);
        assert_eq!(decode(MCAUSE_TIMER), Trap::Timer);
        assert_eq!(decode(2), Trap::Fault);
        assert_eq!(decode(7), Trap::Fault);
    }
}
