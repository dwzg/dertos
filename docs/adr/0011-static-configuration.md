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
6. **A generator writes the tables.** `system.toml` lists the tasks:
   name, priority, criticality, the sizes of the stack, of the code and of
   the variables, the tasks it sends messages to (ADR 0015) and the tasks it notifies (ADR 0016). The board's build script gives this description
   and the machine's memory to `dertos-config`, which takes each task's
   stack and variables from the top of the RAM and its code from the top
   of the flash, and gives the kernel what is left of both. The same
   layout tells the linker where the kernel and each task go (ADR 0014),
   so nothing is linked into memory of another owner. What depends on the
   machine stays with the board; one description serves all three.
7. **Every generated region is a power of two in size and aligned to its
   size.** The ARMv7-M MPU can express nothing else, and the other two can
   express that exactly, so a system is laid out the same way everywhere.
   A size that is not a power of two is refused, not rounded.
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
  memory that exists and that what it tells the linker matches the regions
  (`docs/verification/trusted-base.md`). Separation is the validator's
  verdict.
- A task has its stack, its code and its variables, each a private region
  (ADR 0014), and no other memory but the registers of a device that it
  is given (ADR 0017).
- Shared memory costs two table entries, and the pair must agree on its
  addresses by construction of whoever writes it. A pair that does not
  agree is still safe: the validator judges every overlap, whatever was
  intended.
- The check compares every region with every other one. That is quadratic,
  which is acceptable for the tens of regions a sensor has, and it runs
  once at build time and once at boot.
- Who may send messages to whom is a third flat table, `channels`, added
  with ADR 0015. It carries the rule of ADR 0009 about dependencies. The
  rule about faults came with ADR 0018: what a fault of a task means is
  a field of the task's entry, and the validator judges it.
- Who may notify whom, and with what, is a fourth flat table, `signals`,
  added with ADR 0016. The validator does not judge it: a notification
  makes nobody wait, so no rule about urgency or criticality applies.
- Which interrupt belongs to which task is a fifth flat table,
  `interrupts`, added with ADR 0017, which the validator does not judge
  either. The registers of a device are a region of the task that has it,
  like any other; the generator takes them from the list of devices that
  the board's build script gives it for the machine.
- The sleep states of the machine are a sixth flat table, `sleeps`, added
  with ADR 0019, and how deep a task lets the machine sleep is a field of
  the task's entry. The validator judges neither: a task can only make
  the sleep lighter.
- A time budget is a field of the task's entry too, added with ADR 0020.
  The validator accepts only a budget that is some time and no more than
  its period.
