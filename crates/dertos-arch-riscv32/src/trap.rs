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

use dertos_kernel::{Mirror, Registers, Trap};

// Positions of registers within a context.
const RA: usize = 0;
const SP: usize = 1;
/// Where the six words of a system call are: a0 to a5.
const WORDS: Range<usize> = 9..15;

/// A return address at which nothing can be executed, so a task that
/// returns from its entry function is stopped as faulted instead of running
/// into arbitrary code.
const FAULT_ON_RETURN: u32 = 0;

/// The `mcause` values the kernel distinguishes; all others are faults.
const MCAUSE_SYSCALL: u32 = 8;
const MCAUSE_TIMER: u32 = 0x8000_0007;
const MCAUSE_EXTERNAL: u32 = 0x8000_000B;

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
    pub fn new(stack: &mut [u32], entry: u32) -> Option<Self> {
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
            pc: entry,
        })
    }

    /// The part of the task's stack that the kernel relies on: none of its
    /// content, only that the stack pointer is in it.
    pub fn stack(&self) -> Range<u64> {
        let stack_pointer = u64::from(self.registers[SP]);
        stack_pointer..stack_pointer
    }
}

impl Mirror for Context {
    type Image = Self;

    fn mirror(self) -> Self {
        Self {
            registers: self.registers.map(|register| !register),
            pc: !self.pc,
        }
    }
}

// IMPLEMENTS: REQ-SHL-001
// IMPLEMENTS: REQ-IPC-005
impl Registers for Context {
    fn words(&self) -> [u32; 6] {
        let mut words = [0; 6];
        words.copy_from_slice(&self.registers[WORDS]);
        words
    }

    fn set_words(&mut self, words: [u32; 6]) {
        self.registers[WORDS].copy_from_slice(&words);
    }
}

/// Decodes the trap cause that the processor reported into the kernel's
/// terms.
// IMPLEMENTS: REQ-SHL-001
// IMPLEMENTS: REQ-FLT-002
// IMPLEMENTS: REQ-IRQ-004
pub fn decode(mcause: u32) -> Trap {
    match mcause {
        MCAUSE_SYSCALL => Trap::Syscall,
        MCAUSE_TIMER => Trap::Timer,
        MCAUSE_EXTERNAL => Trap::Interrupt,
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
    # User mode has no access to memory until the kernel loads the regions
    # of a task: every protection entry is off.
4:  csrw pmpcfg0, zero
    csrw pmpcfg1, zero
    csrw pmpcfg2, zero
    csrw pmpcfg3, zero
    # Enable the machine timer interrupt and the interrupts of devices.
    # They are taken only in the idle loop and in tasks, because the kernel
    # itself runs with interrupts off.
    li t0, 0x880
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
    la t0, dertos_idle
    csrw mepc, t0
    li t0, 0x1880
    csrs mstatus, t0            # previous privilege: machine; interrupts on
    mret
dertos_idle:
    wfi
    j dertos_idle

kernel_failure:
    j kernel_failure
"#
);

#[cfg(test)]
mod tests {
    use super::*;

    /// Where the task of the tests starts.
    const ENTRY: u32 = 0x8000_0400;

    #[repr(align(16))]
    struct Stack([u32; 64]);

    // TESTS: REQ-KRN-004
    #[test]
    fn the_mirror_of_saved_registers_has_every_bit_inverted() {
        let zeros = Context {
            registers: [0; 31],
            pc: 0,
        };
        let ones = Context {
            registers: [u32::MAX; 31],
            pc: u32::MAX,
        };
        assert_eq!((zeros.mirror(), ones.mirror()), (ones, zeros));
    }

    // TESTS: REQ-SHL-001
    // TESTS: REQ-CTX-001
    #[test]
    fn a_task_starts_at_the_top_of_its_stack_which_is_left_alone() {
        let mut stack = Stack([0xAAAA_AAAA; 64]);
        let top = stack.0.as_ptr_range().end.addr() as u32;
        let context = Context::new(&mut stack.0, ENTRY).unwrap();

        assert_eq!(context.registers[SP], top);
        assert_eq!(context.registers[RA], FAULT_ON_RETURN);
        assert_eq!(context.pc, ENTRY);
        assert_eq!(context.stack(), u64::from(top)..u64::from(top));
        assert_eq!(stack.0, [0xAAAA_AAAA; 64]);
    }

    // TESTS: REQ-SHL-001
    #[test]
    fn a_stack_that_ends_where_no_stack_may_end_is_refused() {
        let mut stack = Stack([0; 64]);
        assert_eq!(Context::new(&mut stack.0[..63], ENTRY), None);
        assert_eq!(Context::new(&mut stack.0[..62], ENTRY), None);
        assert!(Context::new(&mut stack.0[..60], ENTRY).is_some());
    }

    // TESTS: REQ-SHL-001
    // TESTS: REQ-IPC-005
    #[test]
    fn the_words_of_a_system_call_are_six_registers_of_the_context() {
        // Each register holds its number: a0 is x10.
        let mut context = Context {
            registers: core::array::from_fn(|index| index as u32 + 1),
            pc: 0,
        };
        assert_eq!(context.words(), [10, 11, 12, 13, 14, 15]);
        context.set_words([1, 2, 3, 4, 5, 6]);
        assert_eq!(context.words(), [1, 2, 3, 4, 5, 6]);
        // No other register has changed.
        let others = |index: &usize| !WORDS.contains(index);
        assert!(
            (0..31)
                .filter(others)
                .all(|index| context.registers[index] == index as u32 + 1)
        );
        assert_eq!(context.pc, 0);
    }

    // TESTS: REQ-SHL-001
    // TESTS: REQ-IRQ-004
    #[test]
    fn traps_are_decoded() {
        assert_eq!(decode(MCAUSE_SYSCALL), Trap::Syscall);
        assert_eq!(decode(MCAUSE_TIMER), Trap::Timer);
        assert_eq!(decode(MCAUSE_EXTERNAL), Trap::Interrupt);
        assert_eq!(decode(2), Trap::Fault);
        assert_eq!(decode(7), Trap::Fault);
        assert_eq!(decode(11), Trap::Fault);
    }
}
