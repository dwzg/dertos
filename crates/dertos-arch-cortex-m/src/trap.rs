//! Boot, trap entry and exit, and the layout of a saved task context.
//!
//! Tasks run in unprivileged thread mode on the process stack. The kernel
//! runs in handler mode on the main stack, and never nests: all exceptions
//! have the same priority. When no task is runnable the processor returns to
//! the idle loop, which is the end of the reset code, in thread mode on the
//! main stack.
//!
//! A saved context is sixteen words on the task's own stack: r4-r11, saved
//! by the handler below, then r0-r3, r12, lr, pc and xPSR, saved by the
//! processor on exception entry.

use dertos_kernel::Cause;

/// The number of words in a saved context.
pub const CONTEXT_WORDS: usize = 16;

// Positions of registers within a saved context.
const R0: usize = 8;
const R1: usize = 9;
const R2: usize = 10;
const LR: usize = 13;
const PC: usize = 14;
const XPSR: usize = 15;

/// The Thumb state bit of the program status register; always set on
/// Cortex-M.
const XPSR_THUMB: u32 = 1 << 24;

/// A return address that faults, so a task that returns from its entry
/// function is stopped instead of running into arbitrary code.
const FAULT_ON_RETURN: u32 = 0xFFFF_FFFF;

/// Trap codes passed from the assembly below to `dertos_trap`.
const TRAP_SYSCALL: u32 = 0;
const TRAP_TIMER: u32 = 1;

/// Writes the initial context of a task that starts at `entry` to the top of
/// `stack`, and returns the stack pointer to resume the task with.
///
/// Returns `None` if the stack is too small for a context, or does not end
/// at a multiple of eight bytes, as the Arm procedure call standard
/// requires.
pub fn init_stack(stack: &mut [u32], entry: extern "C" fn() -> !) -> Option<usize> {
    if !stack.as_ptr_range().end.addr().is_multiple_of(8) {
        return None;
    }
    let context = stack.last_chunk_mut::<CONTEXT_WORDS>()?;
    *context = [0; CONTEXT_WORDS];
    context[LR] = FAULT_ON_RETURN;
    // Addresses fit in 32 bits here.
    context[PC] = program_counter(entry as usize as u32);
    context[XPSR] = XPSR_THUMB;
    Some(context.as_ptr() as usize)
}

/// The program counter of a context that continues at `address`: bit 0 of
/// the address of Thumb code is set, but the program counter has it clear,
/// and the Thumb bit in xPSR carries that information instead.
const fn program_counter(address: u32) -> u32 {
    address & !1
}

/// Decodes a trap into the kernel's terms.
///
/// `code` is the trap code from the assembly below. `context` points to the
/// saved context of the interrupted task, or is null if no task was running.
/// A system call passes its number in r0 and its 64-bit argument in r1 (low
/// half) and r2 (high half).
///
/// # Safety
///
/// If `context` is not null it must point to [`CONTEXT_WORDS`] readable
/// words.
// IMPLEMENTS: REQ-SHL-001
// IMPLEMENTS: REQ-FLT-002
pub unsafe fn cause(code: u32, context: *const u32) -> Cause {
    match code {
        TRAP_SYSCALL if !context.is_null() => {
            // SAFETY: the caller guarantees that `context` points to a saved
            // context, which contains these registers.
            let (number, low, high) =
                unsafe { (*context.add(R0), *context.add(R1), *context.add(R2)) };
            Cause::Syscall {
                number,
                argument: u64::from(high) << 32 | u64::from(low),
            }
        }
        TRAP_TIMER => Cause::Timer,
        _ => Cause::Fault,
    }
}

// The vector table, the reset handler and the trap handler.
//
// The board must provide:
//   __stack_top, __sbss, __ebss, __sdata, __edata, __sidata   (linker script)
//   dertos_init()                 called once from reset, to set up the kernel
//   dertos_trap(code, context)    called on every trap; returns the context
//                                 to resume, or null to idle
#[cfg(target_arch = "arm")]
core::arch::global_asm!(
    r#"
    .syntax unified

    .section .vector_table, "a", %progbits
    .word __stack_top
    .word dertos_reset
    .word dertos_fault          @ NMI
    .word dertos_fault          @ HardFault
    .word dertos_fault          @ MemManage
    .word dertos_fault          @ BusFault
    .word dertos_fault          @ UsageFault
    .word dertos_fault          @ SecureFault
    .word 0
    .word 0
    .word 0
    .word dertos_svcall
    .word dertos_fault          @ DebugMonitor
    .word 0
    .word dertos_fault          @ PendSV
    .word dertos_systick

    .section .text.dertos_reset, "ax", %progbits
    .global dertos_reset
    .type dertos_reset, %function
    .thumb_func
dertos_reset:
    @ Zero .bss.
    ldr r0, =__sbss
    ldr r1, =__ebss
    movs r2, #0
1:  cmp r0, r1
    bhs 2f
    str r2, [r0], #4
    b 1b
    @ Copy .data from flash.
2:  ldr r0, =__sdata
    ldr r1, =__edata
    ldr r2, =__sidata
3:  cmp r0, r1
    bhs 4f
    ldr r3, [r2], #4
    str r3, [r0], #4
    b 3b
4:  bl dertos_init
    @ Enter the kernel for the first time by making the SysTick exception
    @ pending. What follows is the idle loop.
    ldr r0, =0xE000ED04         @ interrupt control and state register
    mov r1, #0x04000000         @ PENDSTSET
    str r1, [r0]
5:  wfi
    b 5b

    .section .text.dertos_trap_entry, "ax", %progbits
    .type dertos_svcall, %function
    .thumb_func
dertos_svcall:
    movs r0, #0
    b trap

    .type dertos_systick, %function
    .thumb_func
dertos_systick:
    movs r0, #1
    b trap

    .type dertos_fault, %function
    .thumb_func
dertos_fault:
    movs r0, #2
    @ fall through

    @ r0 = trap code, lr = EXC_RETURN.
trap:
    @ A trap taken in handler mode is a failure of the kernel itself. Stop:
    @ nothing that follows could be trusted.
    tst lr, #8
    beq kernel_failure

    @ Save r4-r11, which the processor did not stack, next to what it did:
    @ on the task's stack (EXC_RETURN bit 2 set), or on the main stack if
    @ the idle loop was interrupted. The context of the idle loop then stays
    @ at the top of the main stack for as long as tasks run.
    tst lr, #4
    bne 1f
    push {{r4-r11}}
    movs r1, #0
    b 2f
1:  mrs r1, psp
    stmdb r1!, {{r4-r11}}

2:  bl dertos_trap              @ (code, context) -> context to resume, or 0

    cbz r0, 3f
    @ Resume a task: unprivileged thread mode on the process stack.
    ldmia r0!, {{r4-r11}}
    msr psp, r0
    movs r0, #1
    msr control, r0
    mvn lr, #2                  @ EXC_RETURN 0xFFFFFFFD
    bx lr

    @ Resume the idle loop: privileged thread mode on the main stack.
3:  pop {{r4-r11}}
    movs r0, #0
    msr control, r0
    mvn lr, #6                  @ EXC_RETURN 0xFFFFFFF9
    bx lr

kernel_failure:
    b kernel_failure
"#
);

#[cfg(test)]
mod tests {
    use super::*;

    extern "C" fn entry() -> ! {
        unreachable!("the tests never start a task")
    }

    #[repr(align(8))]
    struct Stack([u32; 32]);

    // TESTS: REQ-SHL-001
    #[test]
    fn initial_context_sits_at_the_top_of_the_stack() {
        let entry: extern "C" fn() -> ! = entry;
        let mut stack = Stack([0xAAAA_AAAA; 32]);
        let base = stack.0.as_ptr() as usize;
        let stack_pointer = init_stack(&mut stack.0, entry).unwrap();

        assert_eq!(stack_pointer, base + (32 - CONTEXT_WORDS) * 4);
        assert_eq!(stack_pointer % 8, 0);
        assert_eq!(stack.0[15], 0xAAAA_AAAA);
        assert_eq!(stack.0[16 + XPSR], 0x0100_0000);
        assert_eq!(stack.0[16 + LR], FAULT_ON_RETURN);
        assert_eq!(stack.0[16 + PC], program_counter(entry as usize as u32));
    }

    // TESTS: REQ-SHL-001
    #[test]
    fn a_stack_that_cannot_hold_a_context_is_refused() {
        let entry: extern "C" fn() -> ! = entry;
        let mut stack = Stack([0; 32]);
        // One word too small, and just large enough.
        let small = 32 - CONTEXT_WORDS + 1;
        assert_eq!(init_stack(&mut stack.0[small..], entry), None);
        assert!(init_stack(&mut stack.0[small - 1..], entry).is_some());
        // Not ending where a stack may end.
        assert_eq!(init_stack(&mut stack.0[..31], entry), None);
    }

    // TESTS: REQ-SHL-001
    #[test]
    fn the_program_counter_has_no_thumb_bit() {
        assert_eq!(program_counter(0x0800_1235), 0x0800_1234);
        assert_eq!(program_counter(0x0800_1234), 0x0800_1234);
    }

    // TESTS: REQ-SHL-001
    #[test]
    fn system_call_registers_are_decoded() {
        let mut context = [0u32; CONTEXT_WORDS];
        context[R0] = 7;
        context[R1] = 0x89AB_CDEF;
        context[R2] = 0x0123_4567;
        // SAFETY: `context` is a full saved context.
        let cause = unsafe { cause(TRAP_SYSCALL, context.as_ptr()) };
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
            assert_eq!(cause(TRAP_TIMER, core::ptr::null()), Cause::Timer);
            assert_eq!(cause(2, core::ptr::null()), Cause::Fault);
            assert_eq!(cause(TRAP_SYSCALL, core::ptr::null()), Cause::Fault);
        }
    }
}
