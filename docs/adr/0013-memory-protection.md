# ADR 0013: The protection unit holds the regions of the running task

Date: 2026-12-06. Status: accepted.

## TL;DR

While a task runs, the processor's memory protection unit holds the regions that the configuration gives to that task and nothing else. The kernel writes them every time it resumes a task. Each architecture has a small function that turns a region into register values; it is model-checked to grant exactly what was asked, and it refuses a region it cannot express exactly. Which regions belong to which task is a table lookup; the proven core is not involved and did not change.

## ELI5

Every job gets a key ring that opens its own drawers and no others. Each time the referee lets a job continue, he hands it its own key ring again, fresh. A job that pulls at a drawer it has no key for is caught by the lock itself, at that moment, and sent off.

## Context

Since ADR 0011 a validated configuration says which memory each task owns,
and the proof says that those regions keep tasks apart. Nothing enforced
it: tasks ran unprivileged but could reach all memory (threat THR-01), and
on Cortex-M the processor wrote a task's registers wherever its stack
pointer pointed (THR-10). The three processors have three different
protection units.

## Decision

1. **One set of regions per task, computed at boot.** For each task the
   board computes the register values of the regions it owns, before the
   task starts. A task whose regions cannot be expressed exactly, or that
   has more than four, does not start, and the system halts
   (`Halt::BadConfig`).
2. **Loaded at every resume.** `Kernel::enter` says which task it resumes;
   the board loads that task's set, whether or not the task changed.
   Registers that a hardware fault has altered are thereby put right at the
   next kernel entry (hazard HAZ-14), and there is no "same task" path that
   could skip the load.
3. **The kernel is not restricted.** On Cortex-M the unit is on with the
   default memory map for privileged code. On RISC-V the entries are not
   locked, so they bind user mode only. The kernel's protection against
   being aimed at foreign memory is ADR 0012, not the protection unit.
4. **Three encoders, each exact.** ARMv8-M: any multiple of 32 bytes.
   ARMv7-M: a power of two of at least 32 bytes, at a multiple of its
   size; no sub-regions. RISC-V: one NAPOT entry, a power of two of at
   least 8 bytes at a multiple of its size. Each is a pure function,
   checked by Kani against the way the hardware decodes the registers
   (REQ-MPU-001, -003, -004), and none can produce a region that is both
   writable and executable (REQ-MPU-002).
5. **Code is one shared region.** All tasks and the kernel are linked into
   one image, so the generator gives every task a region over the whole
   flash that it can read and execute, and not write. Separate code for
   each task needs separate linking and is left for later.
6. **Everything else is off.** The reset code switches off every region of
   the protection unit, so user mode can reach no memory until the kernel
   loads the first task's regions, whatever the registers held before.
7. **A fault taken while the processor enters a system call** (Cortex-M
   saves registers on the task's stack, which can now fail) leaves the call
   pending. The fault handler clears it, so it is not taken for a call of
   the task that runs next.
8. **No stack limit register.** A stack region is exact and private, so
   the first access below it faults; and the kernel checks the stack
   pointer at every entry (ADR 0012). PSPLIM on ARMv8-M would add a third
   mechanism for the same event, on one architecture only.

## Consequences

- A task that reads, writes or executes outside its regions is stopped at
  that instruction, on all three architectures, with the same trace (the
  `isolation` scenario). THR-01 and THR-10 are closed.
- On Cortex-M a stack overflow or a stray stack pointer is caught by the
  processor when it saves registers; on RISC-V, where the processor saves
  nothing, by the kernel's own check. Both exist on both.
- Every task can read all of the flash: the code and constants of the
  kernel and of every other task. Nothing secret may be placed there. It
  cannot write the flash, and kernel code that it runs itself runs
  unprivileged, with the task's own memory only. Decided for the start of
  Phase 3: each task is a crate of its own, linked separately into a flash
  region of its own. For Phase 6, with key storage: a region for secrets
  that no task's code region covers.
- Memory protection stays the mechanism that isolation rests on. It holds
  whatever the code of a task is: a compiler fault, unsafe code, or memory
  that a hardware fault has changed. Decided as a second barrier, from the
  start of Phase 3: task crates forbid `unsafe`, a check of `cargo xtask`
  fails the build if one does not, and exceptions (register access for a
  device, the system call stub, test tasks) are listed by name with a
  reason. The safety argument does not lean on this rule: it is a property
  of the source that the kernel cannot verify.
- A task has no access to any peripheral. Drivers get device regions with
  Phase 3.
- Loading costs a handful of register writes per kernel entry. With no
  periodic tick, entries are rare.
- A task has at most four regions. More need a second configuration
  register on RISC-V and more slots on Cortex-M; the limit is one constant
  per architecture.
- Regions of one task may overlap in a valid configuration. ARMv8-M faults
  on an address that two regions cover, so such a task is stopped at its
  first access there: closed, not open. The generator makes no overlapping
  regions.
- Memory that one region makes writable and another executable is refused
  by the validator (REQ-CFG-006), for one task and between tasks, so what
  the encoders guarantee for one region holds for a whole configuration.
- QEMU's models of the three protection units are now part of what the
  tests rest on (`docs/verification/trusted-base.md`). What they cannot
  show: region registers that hold something after reset, and RISC-V
  processors whose protection is coarser than 8 bytes.
