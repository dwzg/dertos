# ADR 0012: A task's registers are kept in kernel memory

Date: 2026-12-06. Status: accepted. Replaces the decision in ADR 0007 to
save a task's context on its own stack.

## TL;DR

When a task is interrupted, the kernel saves its registers in kernel memory, never on the task's stack. On Cortex-M the processor itself still puts eight registers on the task's stack; the kernel never reads them: a system call passes what it has to say in registers that the kernel has saved itself. A proven check stops a task whose stack pointer has left its stack. A task can therefore no longer aim the kernel at memory it does not own.

## ELI5

When a job is interrupted, the referee has to remember where it was. He used to write that on the job's own notepad, at whatever page the job pointed to. A job that cheats could point at someone else's notepad. Now the referee writes in his own notebook and reads only from it. He still checks that the page a job points to is in that job's own notepad, and a job that points elsewhere is sent off.

## Context

In Phase 1 the shell saved the registers of an interrupted task below the
task's stack pointer, with kernel rights (ADR 0007). A task that set its
stack pointer to memory it does not own and then trapped made the kernel
write there (threat THR-10). Memory protection alone does not close this:
the kernel runs privileged, and the protection unit does not stop it.

Two ways to close it were on the table: check the stack pointer before
every save, or do not save through it at all.

## Decision

1. **The trap handler saves registers on the kernel's stack**, as one
   block (a `Context`) that it passes to the kernel. `dertos-kernel` copies
   the block into its table for the interrupted task and copies the block of
   the task to resume back; the handler restores from there. On RISC-V the
   block is every register and the program counter. On Cortex-M it is the
   process stack pointer and r4-r11.
2. **On Cortex-M the processor saves r0-r3, r12, lr, pc and xPSR on the
   task's stack itself**; software cannot change that. The kernel writes
   such a frame once, to start a task, on a stack region it has validated.
   With memory protection on (ADR 0013) the processor's own write is
   checked against the task's regions, and a stack pointer outside them
   is a fault of the task.
3. **The stack pointer is checked at every entry from a task**, on every
   architecture, by `stack_holds` in the proven core: the stack pointer, and
   on Cortex-M the frame above it, must lie in the task's stack region.
   Otherwise the task is stopped as faulted, and a system call that it
   makes is not carried out.
4. **The check is the same on RISC-V**, where the processor saves nothing
   on the stack. A stack pointer outside the stack is a fault of the task
   on every architecture, so the three behave alike and a stack overflow is
   noticed at the next kernel entry.
5. **A system call passes its number and its arguments in registers of
   the block**, so the kernel never reads a task's stack. On Cortex-M
   these are r4, r5 and r8 to r11, not the registers of the frame: the
   compiler lets a function pass values in them, and the handler saves
   them in kernel memory. *Added with Phase 3; before that the kernel read
   r0 to r2 from the frame, after the check of item 3.* What the kernel
   hands back to a task, a message (ADR 0015), it writes into the same
   registers in its own memory.

## Consequences

- The kernel writes to a task's memory once, before the task first runs,
  and never reads it.
- The trap handlers are shorter: no separate path for a trap from the idle
  loop, and no arithmetic on a task's stack pointer.
- Every kernel entry copies a block in and a block out: ten words on
  Cortex-M, thirty-two on RISC-V. With no periodic tick, entries are rare.
- A task must keep its stack pointer in its stack region at all times. Code
  that uses another stack (its own coroutines, for example) must place it
  inside the stack region.
- Without memory protection, the Cortex-M processor would write its frame
  wherever the stack pointer points before the kernel stops the task. With
  it (ADR 0013), that write faults, and THR-10 is closed on Cortex-M too.
