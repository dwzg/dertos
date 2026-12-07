//! DeRTOS task-side library.
//!
//! A task is a program of its own, linked with `task.x` into the memory
//! that the description of the system gives it. This crate is what such a
//! program starts through and talks to the kernel with:
//!
//! ```ignore
//! #![no_std]
//! #![no_main]
//! #![forbid(unsafe_code)]
//!
//! dertos_user::task!(main);
//!
//! fn main() -> ! {
//!     loop {
//!         dertos_user::sleep_until(wake_at);
//!     }
//! }
//! ```
//!
//! The kernel starts a task at the first address of its code, where the
//! linker script puts the start-up code below. That code sets up the
//! task's variables and calls the function that [`task!`] names.

#![no_std]
#![allow(
    unsafe_code,
    reason = "A system call is a trap instruction, which needs inline assembly"
)]
#![cfg(any(target_arch = "arm", target_arch = "riscv32"))]

use core::arch::asm;
use core::panic::PanicInfo;

use dertos_core::kernel::{
    SYS_ENABLE, SYS_NOTIFY, SYS_RECEIVE, SYS_RECEIVE_UNTIL, SYS_REPLY, SYS_RESTART, SYS_SEND,
    SYS_SLEEP_UNTIL,
};

/// What a task sends to another, and what it gets as an answer: four words,
/// which travel in registers. What they mean is for the two tasks to agree.
pub type Message = [u32; 4];

/// What the kernel leaves in the first word of a call when it has handed a
/// message to the caller (`dertos_kernel::OK`).
const OK: u32 = 0;

/// What it leaves there when it has handed notifications to the caller
/// (`dertos_kernel::NOTIFIED`).
const NOTIFIED: u32 = 1;

/// What a task gets when it asks for a message.
pub enum Received {
    /// A message, and the task that sent it. That task waits until it is
    /// answered with [`reply`].
    Message {
        /// The task that sent the message.
        from: usize,
        /// The message.
        message: Message,
    },
    /// The notifications that tasks have set for this one since it last
    /// got some: one bit each, and at least one.
    Notifications(u32),
}

/// Declares the function that the task runs: one that takes nothing and
/// never returns.
///
/// The name it is given to the start-up code under needs an unsafe
/// attribute. It is written here so that a task can forbid unsafe code.
#[macro_export]
macro_rules! task {
    ($main:path) => {
        #[unsafe(no_mangle)]
        extern "C" fn dertos_task_main() -> ! {
            $main()
        }
    };
}

/// Sleeps until kernel time reaches `wake_at` ticks. Returns at once if that
/// time has already passed.
pub fn sleep_until(wake_at: u64) {
    syscall(
        SYS_SLEEP_UNTIL,
        0,
        [wake_at as u32, (wake_at >> 32) as u32, 0, 0],
    );
}

/// Sends `message` to task `to` and waits for its answer.
///
/// Returns `None` if there is no answer and never will be: the task has
/// faulted, before it took the message or before it answered. A task that
/// sends to a task that its system does not let it send to is stopped.
// IMPLEMENTS: REQ-IPC-005
pub fn send(to: usize, message: Message) -> Option<Message> {
    let (status, _, answer) = syscall(SYS_SEND, to, message);
    (status == OK).then_some(answer)
}

/// Waits for a message or for notifications, and returns what has come.
/// Notifications come first, and all at once.
// IMPLEMENTS: REQ-IPC-005
// IMPLEMENTS: REQ-NTF-004
pub fn receive() -> Received {
    let (status, from, message) = syscall(SYS_RECEIVE, 0, [0; 4]);
    if status == NOTIFIED {
        Received::Notifications(message[0])
    } else {
        Received::Message { from, message }
    }
}

/// Waits for a message or for notifications, but no longer than until kernel
/// time reaches `until` ticks. Returns what has come, or `None` if nothing
/// has by then. With a time that has passed it does not wait, and returns
/// what is there.
///
/// The kernel leaves the registers of a task whose wait has ended as they
/// were, so the first word still holds the number of the call.
// IMPLEMENTS: REQ-IPC-007
pub fn receive_until(until: u64) -> Option<Received> {
    let time = [until as u32, (until >> 32) as u32, 0, 0];
    let (status, from, message) = syscall(SYS_RECEIVE_UNTIL, 0, time);
    match status {
        OK => Some(Received::Message { from, message }),
        NOTIFIED => Some(Received::Notifications(message[0])),
        _ => None,
    }
}

/// Sets the notifications `bits` for task `to`, and does not wait: the
/// task gets them when it next asks for a message, or at once if it waits
/// for one. A task that notifies as its system does not let it is stopped.
// IMPLEMENTS: REQ-NTF-004
pub fn notify(to: usize, bits: u32) {
    syscall(SYS_NOTIFY, to, [bits, 0, 0, 0]);
}

/// Lets the interrupt `line` through again. The kernel holds an interrupt
/// back from when it has notified the task that it belongs to, so that the
/// task can first deal with the device that raised it. A task that names
/// an interrupt that is not its own is stopped.
// IMPLEMENTS: REQ-IRQ-003
pub fn enable(line: u32) {
    syscall(SYS_ENABLE, 0, [line, 0, 0, 0]);
}

/// Restarts task `task`, which has faulted and whose supervisor the caller
/// is: it starts anew, with its variables as at its first start and no
/// notification. A task that has not faulted is left alone. A task that
/// restarts a task whose supervisor it is not is stopped.
// IMPLEMENTS: REQ-SUP-003
pub fn restart(task: usize) {
    syscall(SYS_RESTART, task, [0; 4]);
}

/// Answers the message of task `to`, which continues with `message`. A task
/// that answers a task that does not wait for its answer is stopped.
// IMPLEMENTS: REQ-IPC-005
pub fn reply(to: usize, message: Message) {
    syscall(SYS_REPLY, to, message);
}

/// Stops the calling task for good, by making a system call that does not
/// exist: the kernel stops the task as faulted.
pub fn stop() -> ! {
    loop {
        syscall(u32::MAX, 0, [0; 4]);
    }
}

/// Makes system call `number`, which names task `partner` and carries
/// `message`. Returns the same three as the kernel has left them.
///
/// This is safe to call with any values: the kernel validates everything,
/// and an unknown number stops the calling task as faulted.
pub fn syscall(number: u32, partner: usize, message: Message) -> (u32, usize, Message) {
    let (mut number, mut partner) = (number, partner);
    let [mut first, mut second, mut third, mut fourth] = message;
    // SAFETY: the instruction traps into the kernel, which reads six
    // registers, writes to none but these six, and restores every other
    // register before the task continues. On Cortex-M these are registers
    // that the kernel saves in its own memory, so that it need not read the
    // task's stack.
    unsafe {
        #[cfg(target_arch = "arm")]
        asm!(
            "svc 0",
            inout("r4") number, inout("r5") partner,
            inout("r8") first, inout("r9") second, inout("r10") third, inout("r11") fourth,
            options(nostack),
        );
        #[cfg(target_arch = "riscv32")]
        asm!(
            "ecall",
            inout("a0") number, inout("a1") partner,
            inout("a2") first, inout("a3") second, inout("a4") third, inout("a5") fourth,
            options(nostack),
        );
    }
    (number, partner, [first, second, third, fourth])
}

/// A task that panics stops, and no other task is affected.
#[panic_handler]
fn panic(_: &PanicInfo) -> ! {
    stop()
}

// IMPLEMENTS: REQ-TSK-002
/// The start-up code of a task. The kernel starts the task here, on its own
/// stack and with no access to anything but its own regions.
///
/// The linker script provides `__sbss`, `__ebss`, `__sdata`, `__edata` and
/// `__sidata`. The task provides `dertos_task_main`, through `task!`. That
/// function never returns. It is jumped to, not called: if it returns all
/// the same, it returns to the address that the kernel started the task
/// with, which faults.
mod start {
    #[cfg(target_arch = "arm")]
    core::arch::global_asm!(
        r#"
    .syntax unified

    .section .text.dertos_task_start, "ax", %progbits
    .global dertos_task_start
    .type dertos_task_start, %function
    .thumb_func
dertos_task_start:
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
4:  b dertos_task_main
    "#
    );

    #[cfg(target_arch = "riscv32")]
    core::arch::global_asm!(
        r#"
    .section .text.dertos_task_start, "ax", @progbits
    .global dertos_task_start
dertos_task_start:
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
4:  tail dertos_task_main
    "#
    );
}
