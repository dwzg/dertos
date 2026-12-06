# ADR 0011: The static configuration is two flat tables

Date: 2026-12-06. Status: accepted.

## TL;DR

A system is described by two tables that never change while it runs: its tasks and its memory regions. A region names its owner; a task names its stack. One proven function, `validate`, answers yes or no to the question whether the tables keep tasks apart. Everything else about a configuration (reading `system.toml`, placing regions in memory, explaining why a configuration was refused, fitting regions to a processor's protection unit) happens outside the proven core. A generator writes the tables from a short description of the tasks, and the kernel runs the validator again before it starts the first task.

## ELI5

Before the device is built, someone writes down two lists: the jobs, and the pieces of memory with a name tag saying whose each piece is. A checker reads both lists and says "fine" or "no". It says "no" if two jobs would share a piece without both agreeing to, if a less important job could scribble on something a more important job uses, or if a job has no private place for its own notes.

## Context

ADR 0003 fixes everything at build time, and ADR 0009 puts the rules that
separate tasks of different criticality into a proven validator. That
validator needs something to validate. Its input has to be simple enough to
state a specification over, to translate with Aeneas, and to review by eye
in a generated file.

## Decision

1. **Two flat tables.** `tasks: &[TaskConfig]` and `regions: &[Region]`
   (`dertos-core::config`). No nesting and no pointers: a region carries
   the index of the task that owns it, or says that the kernel does; a task
   carries its priority, its criticality and the index of the region that
   holds its stack.
2. **Sharing is declared on both sides.** Memory that two tasks use appears
   as two regions over the same addresses, one per task, each with that
   task's access and each marked `shared`. A region that is not marked
   `shared` meets no region of another owner. Kernel regions are never
   shared. Regions of one owner may overlap, within the rule of item 3.
3. **Three kinds of access**: read only, read and write, read and execute.
   Writable and executable memory cannot be written down (REQ-MPU-002),
   and cannot be put together from two regions either: a writable region
   never meets an executable one, whoever owns them (REQ-CFG-006).
4. **The validator answers yes or no.** `validate` returns a `bool`, and the
   theorem about it is an equivalence: it returns `true` exactly for the
   configurations that satisfy the specification `Valid`. Saying *why* a
   configuration is refused is the generator's job; a wrong explanation
   cannot make an invalid configuration pass.
5. **Only what holds on every processor is checked here.** How fine a
   region can be, and whether it must be a power of two, differs between
   the ARMv8-M MPU, the ARMv7-M MPU and RISC-V PMP. Those checks belong to
   each architecture's encoder, which refuses a region it cannot express
   exactly (REQ-MPU-001, REQ-MPU-003, REQ-MPU-004; ADR 0013).
6. **A generator writes the tables.** `system.toml` lists the tasks: the
   name of the entry function, priority, criticality and stack size. The
   board's build script gives this description and the machine's memory to
   `dertos-config`, which places each stack at the top of the RAM, gives
   the kernel everything below, and lets every task read and execute the
   flash. The same layout tells the linker how
   much RAM the kernel has, so nothing is linked into a task's memory.
   What depends on the machine stays with the board; one description
   serves all three.
7. **Every generated region is a power of two in size and aligned to its
   size.** The ARMv7-M MPU can express nothing else, and the other two can
   express that exactly, so a system is laid out the same way everywhere.
   A stack size that is not a power of two is refused, not rounded.
8. **The kernel validates at boot.** `Kernel::boot` runs the validator on
   the tables it was built with and halts before any task runs if they are
   refused (REQ-CFG-004). Tables that were altered after the build, by a
   tool or in flash, are then caught by proven code.

## Consequences

- The specification is short: four conditions (`proofs/DeRTOS/Spec/Config.lean`),
  from which the isolation property follows as a theorem about addresses.
- A reviewer of a generated configuration reads two tables and needs no
  knowledge of the generator.
- The generator is trusted for less than it does: that the regions lie in
  RAM that exists and that the linker script matches the kernel's region
  (`docs/verification/trusted-base.md`). Separation is the validator's
  verdict.
- Tasks share the code in flash, as one region that each of them can read
  and execute (ADR 0013), and have no other memory but their stacks.
- Shared memory costs two table entries, and the pair must agree on its
  addresses by construction of whoever writes it. A pair that does not
  agree is still safe: the validator judges every overlap, whatever was
  intended.
- The check compares every region with every other one. That is quadratic,
  which is acceptable for the tens of regions a sensor has, and it runs
  once at build time and once at boot.
- The rules of ADR 0009 about dependencies and about faults are not in the
  tables yet. They need the communication rights of Phase 3 and the fault
  policy, and extend `TaskConfig` then.
