# ADR 0025: The kernel's stack has a bound that is read from the image

Date: 2026-12-07. Status: accepted and built, for the emulated boards.

## TL;DR

`cargo xtask stack` reads the disassembly of every kernel image, adds up how far each function lowers the stack pointer along the deepest chain of calls, and adds what the trap entry and the processor put on the stack. The result is the most stack that the kernel can ever use. The check fails if that is more than the memory that the layout leaves for the stack. To make the bound exist at all, a kernel image now contains no call and no jump to an address that is computed, except returns: no text formatting of the standard library, no function kept in a variable, no jump tables. The bound is tight: a run of the scenario `ipc` used 1960 of the 2072 bytes that the bound gives it on Cortex-M, and 3884 of 3904 on RISC-V.

## ELI5

A desk has room for a pile of papers of a certain height. Every job puts some papers on the pile and takes them off again when it is done, and a job can hand part of its work to another job, which adds its own. If you know every job, how many papers each adds and whom each can hand work to, you can work out the highest pile that can ever stand on the desk, without waiting for the day on which it falls over. That only works if no job says "I hand this to whoever is written on this note": so there are no such notes.

## Context

The kernel has one stack. It lies above the kernel's variables and grows
towards them. Nothing stops it there: a kernel that needs more stack than
it has writes over its own state, silently. The values kept twice (ADR
0024) would notice some of it, later.

How much stack the kernel needs was not known. It could not be known
either: the board printed through `core::fmt`, which calls through tables
of functions, the kernel kept the function that starts a task in a
variable, and the compiler turned a `match` into a jump through a table.
After any of them, a tool that reads the image cannot say where the
processor goes.

## Decision

1. **A kernel image has no computed call or jump but a return.**
   - The emulated boards print through two functions of their own, one
     for text and one for a number, instead of `core::fmt`.
   - Starting a task is a function of the board (`Board::start`), which
     the compiler calls directly, not a function pointer that the kernel
     keeps. The kernel has one type parameter less, and one value less
     to keep twice.
   - What runs on a device is compiled without jump tables
     (`-C jump-tables=no`, in `.cargo/config.toml`): a `match` becomes
     comparisons. The images became slightly smaller by it.
2. **The bound is read from the image that is built**, not from a second
   build with other options: `llvm-objdump` disassembles it, and the
   check reads two things of every function: by how much its
   instructions lower the stack pointer, all of them added up, and which
   other functions its instructions lead to.
3. **The kernel is entered through two functions**, `dertos_init` and
   `dertos_trap`. The bound is the deepest chain of calls from either,
   and what lies around it:
   - on Cortex-M, what the processor saved of the idle loop (it stays on
     the kernel's stack while tasks run), the ten words that the trap
     entry pushes, and twice what the processor saves for an exception:
     for a fault of the kernel itself and for an interrupt that cannot
     be held back during it. Both end in a loop that uses no stack;
   - on RISC-V, the 32 words that the trap entry saves. A trap while
     the kernel runs stops before it touches the stack.

   These numbers are read from the few lines of assembly of each
   architecture by hand, and stand in the check with their reasons.
4. **What the check cannot follow, it refuses**: a chain of calls that
   comes back to where it began; a jump or call to an address that is
   computed; an instruction that changes the stack pointer other than by
   a constant. Only in functions that the kernel reaches: the reset code
   sets the stack pointer, and may.
5. **The bound is compared with the memory between the end of the
   kernel's variables and the top of its stack**, and with a budget of
   5 KiB. The emulated machines leave the kernel megabytes, so there the
   budget is what notices a step change.
6. **The bound is compared with what a run uses.** `cargo xtask inject`
   stops the machine whenever the processor waits (ADR 0023). It now
   also looks how far down the kernel's stack has been written, and
   fails if that is further than the bound. This tests the check itself:
   a bound that is too small because the check misreads an instruction,
   or because one of the numbers read by hand is wrong, is exceeded by
   an ordinary run, since the bound is tight.
7. **No interrupt is taken while the kernel starts on Cortex-M.** The
   reset code holds interrupts back until the kernel is set up, and a
   fault in that time stops in the trap entry. Before, an interrupt of a
   device or a fault during the start entered a kernel that was not
   there yet. Found while working out what can lie on the stack at the
   same time. RISC-V already did both.

## What it costs

- **No `core::fmt` in a kernel image.** A board that prints writes text
  and numbers itself. The self-test, which is no kernel, is not checked.
- **No function pointer and no `dyn` in the kernel, its architecture and
  its board.** The check refuses the image, with the instruction and the
  function it is in.
- **No jump tables.** Comparisons in a row are slower than a table for a
  `match` with many arms. The kernel has few.

## What it does not do

- **It does not make the stack smaller.** Starting needs the most: the
  kernel is built on the stack and then moved to its place, so the start
  needs about as much stack as the kernel has variables. Building it in
  place would roughly halve the bound; it needs unsafe code in the
  kernel, or help from the language that is not there yet.
- **It does not stop a stack that overflows all the same**, by a fault
  of the hardware or an error in this check. On a real board the stack
  can lie below the variables, at the start of the RAM, so that an
  overflow leaves the RAM and faults; on the emulated machines other
  memory lies there. Left for the hardware phase.
- **It does not bound the stacks of tasks.** A task that overflows its
  stack is stopped by the memory protection (ADR 0013).
- **It does not prove the disassembler right**, or that the compiler
  never lowers the stack pointer in a loop. The run that is measured
  speaks for both.
- **It does not cover a processor that saves more at an exception**: one
  with a floating-point unit in use, or one that changes between its
  secure and non-secure states. Neither is used yet.

## Measurement

The most stack that the kernel of a scenario can use, in bytes, with
four tasks (`ipc`) and with six (`isolation`):

| | To start | At a trap |
|---|---|---|
| Cortex-M, four tasks | 2072 | 1884 |
| Cortex-M, six tasks | 2376 | 2092 |
| RISC-V, four tasks | 3904 | 2432 |
| RISC-V, six tasks | 4496 | 2640 |

RISC-V saves 32 registers for each task, Cortex-M ten in the kernel's
memory.

Used by a run, seen while the processor waits:

| | `ipc` | `budget` |
|---|---|---|
| Cortex-M (both machines) | 1960 of 2072 | 1352 of 1468 |
| RISC-V | 3884 of 3904 | 2700 of 2720 |

On Cortex-M, 72 bytes of the difference are for a fault of the kernel,
which does not happen in a run. What is left, 20 to 44 bytes, is memory
that the deepest function sets aside and a run need not write to, and on
Cortex-M the word that only aligns the stack pointer.

## Consequences

- HAZ-01 names the kernel's stack as a cause and this check as what
  covers it; HAZ-10 names the start of the kernel on Cortex-M.
- Two seeded faults must make `cargo xtask stack` fail: a function of
  the kernel that takes 4 KiB more stack, and a build with jump tables.
  One must make `cargo xtask inject` fail: a check that does not count
  what `sub` takes from the stack pointer, whose bound a run exceeds.
- REQ-KRN-004 no longer lists the function that starts a task among what
  is kept twice: there is no such value any more.
- The disassembler joins the trusted base.
- Without the formatting code of the standard library a kernel image is
  about 2 KiB smaller: at most 11.7 KiB, where it was 13 to 14. The size
  check allows 13 KiB again (15 since ADR 0024).
