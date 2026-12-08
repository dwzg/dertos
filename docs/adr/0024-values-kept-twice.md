# ADR 0024: What the kernel and a board keep between two entries is kept twice

Date: 2026-12-07. Status: accepted and built, for the kernel and for the emulated boards.

## TL;DR

Everything that the kernel keeps from one entry to the next (the state of every task, its notifications, its budget, its saved registers, the task that runs, the time of the last entry, where its tables are) is now kept twice, the second copy with every bit inverted, and so is what a board keeps (its clock, what it loads into the protection unit). One small type, `Twice`, is the only way to write such a value and the only way to read it: writing writes both copies, reading compares them, and the system halts if they do not fit. Measured by injecting single bits into running systems: of 150 bits changed in the kernel's memory, 9 changed what the system did unnoticed before; now none does, 104 halt it, and the test fails if one ever goes unnoticed again.

## ELI5

You write an important number on a note, and on a second note the same number in mirror writing. Before you use the number you hold the two notes together. If somebody smudged one of them, they no longer match, and you stop instead of using a wrong number.

## Context

At every entry the kernel checks that its state is one that an entry can
have left (REQ-KRN-003, ADR 0010). That check finds a state that makes no
sense. It cannot find a value that is wrong and still makes sense: a
wake-up time that is later than it was, a budget with more left, a
notification that was not there, a changed register of a task. Such
values have no invalid form.

ADR 0023 counted it: of 150 single bits changed in the kernel's memory, 9
changed what the system did and the kernel did not notice.

## Decision

1. **A value and its mirror.** `Twice<T>` holds a value and a second copy
   with every bit inverted. `Twice::new` and `Twice::set` write both;
   `Twice::get` gives the value only if the second copy is still the
   mirror of the first.
   Its fields are private, so no code can write one copy and forget the
   other, or read a value and skip the comparison.
2. **Everything that changes from entry to entry is a `Twice`**: per
   task one record (the three numbers of its state, its notifications,
   what is left of its budget and until when) and its saved registers;
   the task that runs; the time of the last entry.
3. **Compared before use, and halted if they differ**
   (`Halt::StateCorrupt`). The records of all tasks, the task that runs
   and the time are used at every entry, so they are compared at every
   entry. Registers are compared when they are needed: when their task is
   resumed, and when a message is handed over from or to them. The
   registers of the task that was running are replaced at an entry, not
   read.
4. **Inverted, not equal.** Two equal copies would still be equal after a
   fault that sets a stretch of memory to zeros or to ones. A value and
   its mirror are not.
5. **In the shell, not in the core.** The core decides on a task table
   that the shell hands it; how the table is kept between entries was the
   shell's business before (ADR 0010). `Twice` is twenty lines of safe
   code without a decision in them. The proven statement about the check
   of the state is unchanged, and now holds for a table of which both
   copies agreed.
6. **An architecture says what the mirror of its saved registers is**
   (`Mirror`, which `Registers` now requires): every register inverted.
7. **What does not change is kept twice as well**: where the six tables
   of the system are and how long each is, and the function that starts
   a task. They are written once, and a changed bit in one of them sends
   the kernel to other tables. Safe Rust cannot invert a reference, so
   the mirror of a value may be of another type (`Mirror::Image`): for
   the tables it is their addresses and lengths as numbers, inverted.
   (Since ADR 0025 the function that starts a task is a function of the
   board that the compiler calls directly, and no value to keep.)
8. **A board keeps what it keeps in the same way.** The kernel owns its
   board and cannot keep it twice for it: a board has registers of
   devices behind it. The emulated boards keep their clock (on Cortex-M
   the time when the counter was started and for how long; on RISC-V the
   address of the timer), the address of the interrupt controller, the
   count of kernel entries that the scenarios print, and for each task
   the values that are loaded into the memory protection unit when it is
   resumed. All through the same `Twice`.
9. **The injection of faults is strict for the kernel's memory** (ADR
   0023): `cargo xtask inject` fails if a changed bit there ends in
   anything but a halt or no difference. `cargo xtask deep` seeds a
   kernel that does not compare the copies, and the injection must fail.

## What it costs

- Memory: every value twice. On the emulated machines with five tasks
  the kernel's memory grows from about 630 bytes to 1300 on Cortex-M and
  from about 1000 to 2040 on RISC-V; the larger part is registers.
- Time: one comparison per word of a task's record at every entry, and
  one per register when registers are used. No loop over all registers
  of all tasks.
- Code: about 1.5 KiB more in a kernel image on Cortex-M and 1.9 KiB on
  RISC-V, which is now 13 to 14 KiB on the emulated machines. The size
  check allows 15 KiB (12 before). Most of it is comparisons that the
  compiler places wherever a value is read.

## What it does not do

- **A change to both copies that still fits** is not noticed: the same
  bit in both. Two faults, not one.
- **Registers of a task that is never resumed** are never compared. A
  check of everything at some interval, used or not, came with ADR 0026,
  for a system that declares `check`: a fault that lies unnoticed for
  long can meet a second one.
- **A value that changes while the kernel uses it**, after the
  comparison, is used.
- **The stack of the kernel** is not kept twice. While the processor
  waits, nothing on it is used again. While the kernel runs, it is.
- **Not injected**: a bit that changes while a task or the kernel runs
  (ADR 0023). The claim that is tested is about the time in which the
  processor waits, which is most of the time of a sensor.
- **A board that keeps something outside a `Twice`** is not found by the
  compiler. For the emulated boards the injection finds it; a real board
  needs the same care, and the same test once it can be run there.

## Measurement

`cargo xtask inject` (ADR 0023), 25 bits in each of two scenarios on each
of three machines, changed in the kernel's memory while the processor
waits:

| | Halted | Harmless | Unnoticed | Hung |
|---|---|---|---|---|
| Before | 15 | 126 | 8 | 1 |
| The kernel's own values twice | 85 | 59 | 6 | 0 |
| The board's values and the places of the tables as well | 104 | 46 | 0 | 0 |

The six bits of the second line were in what the board keeps: its count
of entries, its clock, the values for the protection unit.

More bits halt the system than went unnoticed before, because a changed
bit in a value that would never have been read again, or in a register
that held nothing of use, is now found as well. Halting for a fault that
would have done no harm is the price of not having to know which faults
do harm.

The image of the kernel, which this step does not touch, stays reported
only: of 150 bits changed there, 144 kept the system from starting and 6
hung the machine before the check had run or a task had started.
(Since ADR 0029 a bit changed in the kernel's image must keep the system
from starting: the first stage refuses it.)

The bits are other bits than before: they are chosen anew when the
programs change. These are counts of a small sample, not rates.

## Consequences

- HAZ-08: the values that the check of the state could not judge are
  covered, for everything that the kernel and the emulated boards keep
  in memory between two entries. HAZ-14: what is loaded into the
  protection unit is checked before it is loaded.
- The tests of the check of the state (REQ-KRN-003) now change both
  copies, because a change to one is found before that check runs.
- A kernel entry reads every value through a comparison. Code that keeps
  something new between entries has to make it a `Twice`, or say why not.
