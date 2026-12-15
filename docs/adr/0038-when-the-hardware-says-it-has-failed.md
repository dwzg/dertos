# ADR 0038: When the hardware says that it has failed

Date: 2026-12-14. Status: accepted. Built on the Arm boards, tested on the
emulators and tried on the NUCLEO-U575ZI-Q.

## TL;DR

Some chips say when they have failed: the flash of the STM32U575 reports
a place that it cannot read, through an interrupt that nothing holds back
(NMI). The kernel took that for a fault of the task that happened to run,
and stopped that task; inside the kernel it ended in a loop, without a
word to the board. Now the NMI halts the system with a reason of its own,
`HardwareFailure`, whatever ran. A product enters its safe state there.

## ELI5

A workshop has an alarm for "the building is damaged". Until now, when it
rang, the foreman sent home whichever worker stood nearest, and went on
working. Or, if it rang while the foreman was busy, the foreman froze.
Now everybody stops, the machines go to their safe position, and the
report says that it was the building.

## Context

- The flash of the STM32U575 keeps a code for every 16 bytes, corrects one
  wrong bit and reports two by an NMI (ADR 0037). Other chips report a
  failed clock or a memory error the same way, and so does the device's
  RAM once the chip checks it (ADR 0045).
- On Cortex-M the NMI entry was the fault entry. Tried on the device on
  2026-12-14, with a place that the flash cannot read:
  - A task read it: the task was stopped as faulted. The run ended as if
    all were well, because nothing else was left to run.
  - The kernel read it: the trap entry found that the kernel had been
    interrupted and went into its endless loop. `Board::halt` was not
    called, so a product would not have entered its safe state.
- While a report of a *corrected* bit stands, the flash reports nothing
  else (ADR 0037). One corrected bit at run time would end the reports
  until the next reset.

## Decisions

1. **An NMI halts the system** (REQ-FLT-003), with the new reason
   `Halt::HardwareFailure`. Not as the fault of a task: the task has done
   nothing wrong, a restart of it would meet the same place, and no task
   is responsible for the hardware.
2. **The board does it, not the kernel.** An NMI can come in the middle of
   a kernel entry, whose state is then half written. So the handler
   (`dertos_nmi`, which the vector table names, ADR 0037) never enters the
   kernel and uses nothing that the kernel or the board keeps: it does
   what `Board::halt` does, under the same contract (ADR 0026).
3. **The handler is part of the bound of the kernel's stack** (ADR 0025).
   `cargo xtask stack` adds what it needs to every entry, since it can
   come on top of any: 72 bytes and the handler's own.
4. **On the device every kernel entry takes back the report of a
   corrected bit**, one write to a register, so that the flash goes on
   reporting. That a bit was corrected is not kept or counted.
5. **`cargo xtask inject` makes the interrupt come** on the two emulated
   Arm boards: while the kernel starts, in a kernel entry, and while the
   processor waits. Each must halt the system at once; a seeded fault
   shows that the check notices. While a task runs the debug port of the
   emulator has the rights of the task and cannot do it: that case was
   only tried by hand, on the device. The vector table leads to the same
   handler in all of them.

## Consequences

- On the device, tried by hand: a task that reads such a place, and a
  kernel entry that does (ten times of ten), halt with `hardware failure`.
  Where the flash corrected the place instead, the system ran on and the
  report was taken back. No run of `cargo xtask board` repeats these.
- Found while trying it: a place whose writing was cut off is not bad in
  one way. The flash reported the same place as unreadable at one read
  and corrected it at the next. And it gives the 16 bytes that it read
  last again without a new look. `cargo xtask board cut` therefore asks
  for a place that is reported a thousand times in a row, with another
  read between every two. What the first stage keeps is therefore written
  twice (ADR 0037).
- The instruction cache of the device holds code that it has read. A place
  that decays is noticed when it is read from the flash again.
- A count of corrected bits would say early that a flash wears out. It
  is not there.
- A fault of the processor (not an NMI) inside the kernel still ends in
  the loop of the trap entry, which only a watchdog leaves (HAZ-10).
- The RISC-V port has no handler: the emulated machine has no such
  interrupt, and a real one would have one of its own making.
