# ADR 0023: Faults are injected into running systems through the emulator's debug port

Date: 2026-12-07. Status: accepted and built, on the emulated machines only.

## TL;DR

`cargo xtask inject` changes one bit in a system that the emulator runs, and reads from what the system prints whether the kernel noticed: it halted, nothing changed, or something changed unnoticed. It does so for bits in the image of the kernel, in the images of the tasks, and in the memory of the kernel, on all three machines. A changed bit in the image of a task must keep the system from starting, or the check fails; the other two are measured and reported, because their gaps are known and not closed yet. The first measurement: every one of 150 bits changed in task images was caught, 149 of 150 in the kernel image, and of 150 bits changed in the kernel's memory 9 changed what the system did without the kernel noticing.

## ELI5

A fire drill. Somebody pulls a random wire in the building while everybody works, and watches: does the alarm ring, does nothing happen, or does a machine quietly start doing the wrong thing? The third is the one we want to find before a real fire does.

## Context

ADR 0010 decided that diagnostics are tested by injecting faults, and left
it for Phase 5. Until now faults were injected in two ways:

- Tests on the development machine change bits in the state that the
  kernel keeps, and expect the halt (REQ-KRN-003). They know where each
  value is, and test the logic, not the compiled kernel on its machine.
- `cargo xtask deep` seeds faults into the source code and expects a
  check to fail. That tests the checks, not the diagnostics.

Nothing changed a bit in a system while it ran. So the statements of the
hazard analysis about memory that changes (HAZ-08) and about a program
that changes (HAZ-11) rested on reasoning, and nobody had counted how much
of the kernel's memory the check of its state covers.

## Decision

1. **The debug port of the emulator changes the bit.** QEMU offers the
   remote protocol of GDB on a socket. `xtask` speaks the five requests
   that it needs itself: set and clear a breakpoint, continue, read and
   write a byte. No debugger and no new dependency.
2. **Three kinds of memory.** The image of the kernel and the images of the
   tasks, with their trailers, changed before the machine starts. And the
   memory of the kernel: the one variable that holds its state, the saved
   registers of the tasks, what the board keeps of its clock, and the
   registers of the protection unit for each task.
3. **The verdict is read from what the scenario prints**, and from nothing
   else: *halted*, if it printed what it prints without the fault up to
   some line and then one of the lines with which a board halts because
   something is wrong; *harmless*, if it printed what it always prints;
   *hung*, if it did not end within five seconds; *unnoticed* for
   everything else, also a halt that comes after a line that was wrong.
4. **Which bits is decided by numbers that look random and are the same in
   every run**: 25 bits of each kind, in each of two scenarios (`ipc` and
   `budget`), on each of the three machines. A run can be repeated bit for
   bit as long as the programs are the same.
5. **A changed bit in the image of a task must end in the halt for a bad
   image, with nothing printed before it.** Anything else fails the check.
   The other two kinds are reported and fail nothing yet. For the image of
   the kernel, a bit in the code that checks the images is the gap that
   ADR 0022 names. For the memory of the kernel, the values that have no
   invalid form are not kept twice yet (step 5.5); when they are, the
   report says whether that closed the gap. (It did: since ADR 0024 a
   changed bit in the memory of the kernel must end in a halt or in no
   difference, or the check fails.)
6. **It runs with `cargo xtask deep`**, and so wherever that runs (the
   verification plan says where). It takes a
   minute and a quarter for the 450 runs.

### Why the memory of the kernel is changed only while the processor waits

The emulator's clock counts instructions, which is what makes a scenario
print the same every time. When the machine is stopped for the debugger
and continues, the emulator moves that clock on to the next alarm, as it
does when the processor has nothing to do. A stop while a task runs
therefore changes what the scenario does, with no fault injected at all:
the first version of this tool stopped at every kernel entry, and the
kernel was entered by the timer for ever.

While the processor waits for the next trap, the clock is moved to the
next alarm in any case. A scenario that is stopped at every such wait
prints exactly what it prints undisturbed; the tool checks that before it
changes a bit. The idle loop of both architectures got a name for the
breakpoint.

A sensor spends most of its time in that wait, so most bits that change
change then. And the kernel checks its state at its next entry, whenever
the bit changed. What is not injected is a bit that changes while the
kernel itself runs.

## First measurement

At the commit that adds the tool, with 25 bits for each line:

| Changed | Halted | Harmless | Unnoticed | Hung |
|---|---|---|---|---|
| Images of the tasks, 150 bits | 150 | 0 | 0 | 0 |
| Image of the kernel, 150 bits | 149 | 0 | 0 | 1 |
| Memory of the kernel, 150 bits | 15 | 126 | 8 | 1 |

- Every changed bit in a task's image and its trailer kept the system
  from starting (REQ-IMG-004).
- One bit in the kernel's image hung the machine before anything was
  printed: it lies in the code that runs before the images are checked.
  No task ran.
- Most bits of the kernel's memory mean nothing at the moment they are
  changed: registers of a task that has stopped, an entry of a table that
  is not used again. Of those that mean something, the check of the state
  caught 15, and 9 got through: a task ran at another time or another task
  ran, and once nothing ran any more. That is the gap that the hazard
  analysis describes for HAZ-08, now with a number, and the list that
  step 5.5 starts from.

These are counts of a small sample, not rates. They move when the
programs change, because other bits are then chosen.

## Consequences

- The statements about HAZ-08 and HAZ-11 are tested on the compiled
  system, on three architectures, and the hazard analysis carries the
  counts.
- The debug port of QEMU joins what is trusted for tests
  (`docs/verification/trusted-base.md` already lists QEMU). Memory of an
  emulator is not RAM: a bit that changes there is a model of a bit that
  changes in a chip.
- One bit at a time. Several bits, a bit that is stuck, and a bit that
  changes while the kernel runs are not injected.
- The registers of the protection unit themselves are not changed. They
  are loaded anew at every return to a task (REQ-MPU-005), so a change
  while the processor waits cannot last; a change while a task runs is
  HAZ-14, and needs the read-back that is left for a real board.
- A scenario with a changed bit can hang; each one that does costs five
  seconds.
