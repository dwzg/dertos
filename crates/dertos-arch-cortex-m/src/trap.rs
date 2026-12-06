//! Boot, trap entry and exit, and the registers of an interrupted task.
//!
//! Tasks run in unprivileged thread mode on the process stack. The kernel
//! runs in handler mode on the main stack, and never nests: all exceptions
//! have the same priority. When no task is runnable the processor returns to
//! the idle loop, which is the end of the reset code, in thread mode on the
//! main stack.
//!
//! On exception entry the processor itself saves r0-r3, r12, lr, pc and xPSR
//! on the stack of the interrupted task: the frame. The handler below saves
//! the rest, r4-r11 and the process stack pointer, on the kernel's stack as
//! a [`Context`], which the kernel keeps in its own memory. The kernel
//! writes to a task's stack only once: the frame that starts the task.

use core::ops::Range;
use core::ptr;

use dertos_kernel::Trap;

/// The number of words in the frame that the processor saves.
const FRAME_WORDS: usize = 8;

// Positions of registers within the frame.
const R0: usize = 0;
const R1: usize = 1;
const R2: usize = 2;
const LR: usize = 5;
const PC: usize = 6;
const XPSR: usize = 7;

/// The Thumb state bit of the program status register; always set on
/// Cortex-M.
const XPSR_THUMB: u32 = 1 << 24;

/// A return address that faults, so a task that returns from its entry
/// function is stopped instead of running into arbitrary code.
const FAULT_ON_RETURN: u32 = 0xFFFF_FFFF;

/// Trap codes passed from the assembly below to `dertos_trap`.
const TRAP_SYSCALL: u32 = 0;
const TRAP_TIMER: u32 = 1;

/// The registers of an interrupted task that the processor has not saved
/// itself, in the layout that the trap handler below pushes and pops.
// IMPLEMENTS: REQ-CTX-001
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Context {
    /// The process stack pointer, which points to the frame.
    stack_pointer: usize,
    /// Not used. It keeps the kernel's stack aligned to eight bytes.
    padding: usize,
    /// r4-r11.
    callee_saved: [u32; 8],
}

impl Context {
    /// Prepares a task that starts at `entry` on `stack`: writes the frame
    /// from which the processor starts the task to the top of the stack.
    ///
    /// Returns `None` if the stack is too small for a frame, or does not end
    /// at a multiple of eight bytes, as the Arm procedure call standard
    /// requires.
    pub fn new(stack: &mut [u32], entry: extern "C" fn() -> !) -> Option<Self> {
        if !stack.as_ptr_range().end.addr().is_multiple_of(8) {
            return None;
        }
        let frame = stack.last_chunk_mut::<FRAME_WORDS>()?;
        *frame = [0; FRAME_WORDS];
        frame[LR] = FAULT_ON_RETURN;
        // Addresses fit in 32 bits here.
        frame[PC] = program_counter(entry as usize as u32);
        frame[XPSR] = XPSR_THUMB;
        Some(Self {
            stack_pointer: frame.as_ptr().expose_provenance(),
            padding: 0,
            callee_saved: [0; 8],
        })
    }

    /// The part of the task's stack that the kernel relies on: the frame.
    pub fn stack(&self) -> Range<u64> {
        let frame = self.stack_pointer as u64;
        frame..frame.saturating_add(FRAME_BYTES)
    }

    /// Reads the number and the argument of a system call from the frame.
    /// The number is in r0, and the 64-bit argument in r1 (low half) and r2
    /// (high half).
    ///
    /// # Safety
    ///
    /// The addresses of [`stack`](Self::stack) must be readable memory. The
    /// processor keeps the stack pointer aligned to four bytes.
    // IMPLEMENTS: REQ-SHL-001
    pub unsafe fn syscall(&self) -> (u32, u64) {
        let frame = ptr::with_exposed_provenance::<u32>(self.stack_pointer);
        // SAFETY: the caller guarantees that the frame can be read, and
        // these registers are in it.
        let (number, low, high) = unsafe {
            (
                frame.add(R0).read(),
                frame.add(R1).read(),
                frame.add(R2).read(),
            )
        };
        (number, u64::from(high) << 32 | u64::from(low))
    }
}

/// The size of the frame in bytes.
const FRAME_BYTES: u64 = 4 * FRAME_WORDS as u64;

/// The program counter of a frame that continues at `address`: bit 0 of
/// the address of Thumb code is set, but the program counter has it clear,
/// and the Thumb bit in xPSR carries that information instead.
const fn program_counter(address: u32) -> u32 {
    address & !1
}

/// Decodes the trap code from the assembly below into the kernel's terms.
// IMPLEMENTS: REQ-SHL-001
// IMPLEMENTS: REQ-FLT-002
pub fn decode(code: u32) -> Trap {
    match code {
        TRAP_SYSCALL => Trap::Syscall,
        TRAP_TIMER => Trap::Timer,
        _ => Trap::Fault,
    }
}

// The vector table, the reset handler and the trap handler.
//
// The board must provide:
//   __stack_top, __sbss, __ebss, __sdata, __edata, __sidata   (linker script)
//   dertos_init()                 called once from reset, to set up the kernel
//   dertos_trap(code, context)    called on every trap with the `Context` of
//                                 what was interrupted; returns whether to
//                                 resume a task, whose context is then there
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
    @ Switch off every memory protection region. Their content is not
    @ defined after reset, and the kernel later writes only those it uses.
4:  ldr r0, =0xE000ED90         @ MPU_TYPE; the number of regions in bits 15:8
    ldr r1, [r0]
    ubfx r1, r1, #8, #8
    movs r2, #0
6:  cbz r1, 7f
    subs r1, r1, #1
    str r1, [r0, #8]            @ MPU_RNR: select the region
    str r2, [r0, #16]           @ MPU_RASR or MPU_RLAR: not enabled
    b 6b
7:  bl dertos_init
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
    @ A fault while the processor saved registers for a system call leaves
    @ the call pending. Forget it: the task that made it is stopped, and the
    @ call must not be taken for one of the task that runs next.
    ldr r0, =0xE000ED24         @ system handler control and state register
    ldr r1, [r0]
    bic r1, r1, #0x8000         @ SVCALLPENDED
    str r1, [r0]
    movs r0, #2
    @ fall through

    @ r0 = trap code, lr = EXC_RETURN.
trap:
    @ A trap taken in handler mode is a failure of the kernel itself. Stop:
    @ nothing that follows could be trusted.
    tst lr, #8
    beq kernel_failure

    @ Save what the processor did not, as a `Context` on the kernel's stack:
    @ the process stack pointer and r4-r11. r2 fills the unused word. If the
    @ idle loop was interrupted, the kernel ignores all of it.
    mrs r1, psp
    push {{r1, r2, r4-r11}}
    mov r1, sp
    bl dertos_trap              @ (code, context) -> whether to resume a task

    @ The context is now that of the task to resume, if there is one.
    pop {{r1, r2, r4-r11}}
    cbz r0, 3f
    @ Resume a task: unprivileged thread mode on the process stack.
    msr psp, r1
    movs r0, #1
    msr control, r0
    mvn lr, #2                  @ EXC_RETURN 0xFFFFFFFD
    bx lr

    @ Resume the idle loop: privileged thread mode on the main stack, where
    @ its frame has stayed while tasks ran.
3:  movs r0, #0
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
    // TESTS: REQ-CTX-001
    #[test]
    fn a_task_starts_from_a_frame_at_the_top_of_its_stack() {
        let entry: extern "C" fn() -> ! = entry;
        let mut stack = Stack([0xAAAA_AAAA; 32]);
        let frame = stack.0.as_ptr() as usize + (32 - FRAME_WORDS) * 4;
        let context = Context::new(&mut stack.0, entry).unwrap();

        assert_eq!(context.stack_pointer, frame);
        assert_eq!(context.stack_pointer % 8, 0);
        assert_eq!(context.callee_saved, [0; 8]);
        assert_eq!(context.stack(), frame as u64..frame as u64 + 32);
        // Nothing but the frame is written.
        assert_eq!(stack.0[23], 0xAAAA_AAAA);
        assert_eq!(stack.0[24 + XPSR], 0x0100_0000);
        assert_eq!(stack.0[24 + LR], FAULT_ON_RETURN);
        assert_eq!(stack.0[24 + PC], program_counter(entry as usize as u32));
    }

    // TESTS: REQ-SHL-001
    #[test]
    fn a_stack_that_cannot_hold_a_frame_is_refused() {
        let entry: extern "C" fn() -> ! = entry;
        let mut stack = Stack([0; 32]);
        // One word too small, and just large enough.
        let small = 32 - FRAME_WORDS + 1;
        assert_eq!(Context::new(&mut stack.0[small..], entry), None);
        assert!(Context::new(&mut stack.0[small - 1..], entry).is_some());
        // Not ending where a stack may end.
        assert_eq!(Context::new(&mut stack.0[..31], entry), None);
    }

    // TESTS: REQ-SHL-001
    #[test]
    fn the_program_counter_has_no_thumb_bit() {
        assert_eq!(program_counter(0x0800_1235), 0x0800_1234);
        assert_eq!(program_counter(0x0800_1234), 0x0800_1234);
    }

    // TESTS: REQ-SHL-001
    #[test]
    fn a_system_call_is_read_from_the_frame() {
        let frame: [u32; FRAME_WORDS] = [7, 0x89AB_CDEF, 0x0123_4567, 0, 0, 0, 0, 0];
        let context = Context {
            stack_pointer: frame.as_ptr().expose_provenance(),
            padding: 0,
            callee_saved: [0; 8],
        };
        // SAFETY: the stack pointer points to a whole frame.
        assert_eq!(unsafe { context.syscall() }, (7, 0x0123_4567_89AB_CDEF));
    }

    // TESTS: REQ-SHL-001
    #[test]
    fn traps_are_decoded() {
        assert_eq!(decode(TRAP_SYSCALL), Trap::Syscall);
        assert_eq!(decode(TRAP_TIMER), Trap::Timer);
        assert_eq!(decode(2), Trap::Fault);
        assert_eq!(decode(u32::MAX), Trap::Fault);
    }
}
