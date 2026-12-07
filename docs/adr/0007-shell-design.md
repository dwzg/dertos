# ADR 0007: Shell design

Date: 2026-12-06. Status: accepted.

## TL;DR

Every trap is one call of the proven core, and the shell carries out the answer. One trap path per architecture, no nesting, no periodic tick, and tasks are unprivileged from the start.

## ELI5

Whenever anything happens (a task asks for something, the alarm clock rings, a task breaks a rule) the helper asks the referee one question: what now? He never decides on his own. And there is only one door into the kernel, because one door is easier to guard than many.

## Context

Phase 1 needs the first shell: boot, trap handling, context switch and a
clock, on three architectures. The shell is trusted rather than proven, so
every line in it is a cost.

## Decision

- **One kernel entry is one call of the core.** Every trap (system call,
  timer, fault) becomes one event for `dertos_core::kernel::step`, which
  returns the task to run and the next wake-up time. The shell carries the
  decision out and decides nothing itself.
- **Three layers.** An architecture crate holds the assembly and the register
  code. `dertos-kernel` is the architecture-independent glue, in safe Rust.
  A board owns the memory and supplies the clock through the `Board` trait.
- **One trap path per architecture, no nesting.** All Cortex-M exceptions
  share one priority and one handler body; the context switch happens there,
  not in a separate PendSV exception. On RISC-V the kernel runs with
  interrupts off. A trap taken inside the kernel stops the system.
- **Tickless from the start.** The clock is a one-shot alarm for the next
  wake-up: SysTick on Cortex-M, the CLINT on RISC-V. There is no periodic
  tick.
- **Tasks are unprivileged from the start**, although memory protection only
  arrives in Phase 2 (ADR 0013), so that no code ever depends on privilege.
- **A task's context is saved on its own stack**, as the Cortex-M hardware
  already does for half of it. This must change or gain a check in Phase 2
  (threat THR-10). *Replaced by ADR 0012: registers are kept in kernel
  memory.*
- **One board crate for the three QEMU machines.** The scenario and the
  expected trace are shared; only the memory layout and clock rate differ.
- **No startup or runtime crates from outside.** Reset code, vector table and
  linker scripts are written here: they are small, and they are part of the
  trusted base either way.

## Differences from the plan

- No `yield` system call. With fixed priorities and no time slicing, a task
  that yields is selected again at once, so the call would do nothing.
- No `dertos-abi` crate. The only shared item is one system call number,
  which lives in the core where it is decoded.
- The static configuration (`system.toml`, generator, proven validator) moves
  to Phase 2. In Phase 1 a task has a priority and nothing else, and every
  priority is valid: a validator would have nothing to check. Memory regions
  give it its first real content.

## Consequences

- The reference scenario is the main evidence for the shell. It includes a
  computing task that is preempted, and it is checked to fail when a register
  is saved or restored wrongly.
- A Cortex-M interrupt handler that must preempt the kernel is not possible.
  Interrupts are delivered to tasks as notifications (ADR 0017), which
  fits this design.
