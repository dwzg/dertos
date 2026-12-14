# ADR 0044: Settings that never change

Date: 2026-12-15. Status: accepted. Built for the Cortex-M boards, not for
RISC-V.

## TL;DR

Much of what the kernel relies on is set once: that all interrupts have the same priority, so that no trap comes in the middle of another; the rate of the processor; the supply monitor; what the pins do. A fault that changes such a register went unseen. Now the board makes one number of all these registers when the kernel starts, and makes it again at every kernel entry. If it differs, the system halts. On the STM32U575 that takes 4 microseconds at each entry. Changes made on purpose, on the emulated machines and on the chip, each ended in the halt.

## ELI5

Before a journey the crew sets a panel full of switches and then leaves it alone. If one flips by itself on the way, nobody would know until something goes wrong. Now the crew takes a picture of the panel at the start and holds the picture next to the panel every time they pass. If one switch is not as in the picture, they bring everything to a safe stop.

## Context

- HAZ-14: a bit of a configuration register changes by itself. ADR 0043
  covers the protection unit, which changes with every task. This is for
  what does not change.
- **Traps do not nest only because all priorities are equal.** The kernel's
  unsafe code rests on that. If one priority changes, a trap can come in
  the middle of another. The trap code notices it and stops in an endless
  loop, which nothing but a watchdog ends.
- Another setting may go unnoticed for long: a supply monitor that is off
  looks like a good supply.

## Decision

1. **One number for all of them.** Each register, without the bits that the
   chip, the kernel or a task changes, goes into a sum that differs if one
   bit does. The board keeps the number of the start, twice (ADR 0024), and
   the system halts with `StateCorrupt` at the first entry at which it is
   another one (REQ-SET-001).
2. **The processor's settings are the same on every Cortex-M**: how
   priorities are grouped, the priorities of the exceptions and of all
   interrupt lines, what counts as a fault, and which faults have a handler
   of their own. **The chip's are a list of its board**: on the STM32U575
   the clocks, the voltage of the processor, the supply monitor, the pins,
   and which clock counts for the kernel.
3. **At every entry**, as for the protection unit: a trap in the middle of
   another is a danger at the next entry, not after some interval.
4. **Not on the list: what has a reason to change.** The registers of a
   device that a task has are the task's. Which interrupt lines are let
   through changes with every interrupt. Where the table of handlers is
   cannot be checked by a handler: if that changes, the next trap does not
   come here.

## Evidence

- `cargo xtask inject` changes such a bit while the processor waits, in
  three scenarios on both emulated Cortex-M machines: the priority of
  system calls, of the timer and of two interrupt lines, what counts as a
  fault, and which faults have a handler. Each must end in the halt. A
  planted fault leaves the lines out, and must be noticed.
- On the STM32U575, by hand, with code of the board that changes a register
  just before the processor sleeps: the supply monitor off, its line to the
  interrupt closed, the priority of the kernel's clock and of system calls,
  what a pin does, the clock of a device off. Each ended in the halt at the
  next entry. Without the comparison the system ran on with the supply
  monitor off.
- Measured there at 160 MHz: at most 669 cycles for these settings, and 168
  for the protection unit, together some 5 microseconds at each entry.

- The longer entries showed in the scenario `irq`, whose lines are to be out
  within a millisecond of the start of the system: in some runs on the
  device they no longer were. Its lines now begin when nothing else runs.

## Consequences

- A change is found at the next entry, not before.
- Two bits that change at once can cancel each other out in the sum.
- A setting that was wrong at the start stays unnoticed: the number is
  taken from the registers, not from what they ought to be.
- The board of a product lists its own settings (SM-P5). Nothing notices
  one that is missing from the list.
- On RISC-V nothing of this is looked at.
- The energy of it was not measured.
