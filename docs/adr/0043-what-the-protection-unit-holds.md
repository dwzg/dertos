# ADR 0043: What the protection unit holds

Date: 2026-12-14. Status: accepted. Built for every board; amends ADR 0013.

## TL;DR

Memory protection is a handful of registers. The kernel writes them whenever it resumes a task, but nobody looked whether they kept what was written. And a processor has more regions than the kernel uses: the others were turned off at reset and never looked at again, so one that a fault turned on would have opened memory to every task from then on. Now every kernel entry reads the registers back, all regions of them, and the system halts if one is not as the kernel left it. `cargo xtask inject` changes such registers in running systems, and each change has to end in the halt.

## ELI5

Every program in the device lives in a room of its own, and a lock keeps it there. The caretaker sets the lock each time a program is let in, but never checked whether it stayed set. There were also old doors in the wall, locked once on the first day and then forgotten. Now the caretaker tries every lock, the old doors too, each time they come by. If one is not as they left it, everything is brought to a safe stop.

## Context

- HAZ-14: a bit of a configuration register changes by itself. The
  registers of the task that runs are written anew at every return to a
  task (REQ-MPU-005), so a change in them was put right soon, and never
  reported.
- The kernel gives a task at most four regions. A Cortex-M processor
  has eight or more, a RISC-V processor sixteen. The reset code turns all
  of them off, and nothing wrote the rest after that. A change there
  stayed.

## Decision

1. **Every kernel entry reads the unit back before it decides anything**
   (REQ-MPU-006): that the unit is on, the regions that were loaded last,
   and that no other region is on. What was loaded last is known by the
   number of the task, kept twice (ADR 0024). Before the first task runs
   that is no region at all.
2. **A difference halts**, as a changed memory of the kernel does, with the
   same reason. Writing the registers again would hide a fault of the
   hardware that has already let a task reach what it must not.
3. **No interval to declare.** It is a few dozen reads of registers next to
   the processor, so it is done at every entry, and not with the checks
   that a system declares (ADR 0026).
4. **It belongs to the board**, as loading the unit does. The kernel and its
   core are unchanged.

## Evidence

- `cargo xtask inject` changes one bit at a time, while the processor
  waits, in three scenarios on each emulated machine: the bit that turns
  the unit on, the bit that turns on each region, used or not, and one in
  the address of each region that tasks use. On RISC-V likewise, with one
  entry for each four that no task uses. Every change must end in a halt.
- On the STM32U575, by hand, with code of the board that changes a register
  just before the processor sleeps: the unit off, a region on that no task
  uses (the seventh, the eighth), a region that a task uses moved or made
  longer. Each ended in the halt at the next entry. With a kernel that does
  not look at the regions that no task uses, the system ran on.
- Two planted faults must make it fail: regions that no task uses are not
  looked at (Cortex-M), and those that tasks use are not (RISC-V).
- Every scenario prints what it printed before, with the same number of
  kernel entries.

## Consequences

- A change is found at the next kernel entry. Until then the task that
  runs may reach what the change opened. A system in which entries are
  rare bounds that time by a check (ADR 0026), which enters the kernel.
- A change that was there for a while and went away again is not seen.
- A kernel image is about 400 bytes larger. The size check allows 14 KiB,
  where it was 13.
- Not covered: the other settings of the processor and of the chip, such as
  those of the interrupt controller, the clocks and the supply monitor
  (HAZ-14, SM-P5).
