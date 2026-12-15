# ADR 0045: RAM that the chip checks

Date: 2026-12-15. Status: accepted. Built for the NUCLEO-U575ZI-Q and
tried there; the kernel is unchanged.

## TL;DR

The STM32U575 can keep check bits with every word of part of its RAM, if an option bit says so: it corrects one wrong bit in a word when it reads it, and reports two. Every program of a system on the device now has its memory in that part: the first stage, the kernel and the tasks. The first stage clears the RAM at every start, so that the check bits fit, and has the chip raise an NMI for two wrong bits, which halts the system (ADR 0038). The option bit is the product's to set. On the desk it stays off, and `cargo xtask board corrected` turns it on for a run in which a task plants one wrong bit, which is corrected, and then two, which halt the system, and turns it off again. With the check on, a kernel entry takes 11 to 13 % longer, measured.

## ELI5

Each word in the chip's memory can carry a few extra bits that work like a checksum for it. If one bit of the word flips, the chip can tell which one and puts it right as it reads. If two flip, it can tell that something is wrong but not what, and then the system stops safely instead of going on with a wrong number. We moved all the memory the system uses into the part of the chip that does this, cleaned it at every start, and tried it by flipping bits on purpose.

## Context

- HAZ-08: memory changes by itself. What the kernel keeps between two
  entries is kept twice (ADR 0024); the memory of tasks and the kernel's
  stack were not covered (SM-P4).
- The chip (RM0456, 6.3.2): with the option bit `SRAM3_ECC` on, the first
  256 KiB of the third RAM block have seven check bits per word, kept in
  its last 64 KiB. One wrong bit of a word is corrected when it is read,
  two are reported: by a flag and, if a bit says so, an NMI. A byte or a
  half-word that is written makes the chip read the whole word first. The
  correction can be paused with a key, and words are then written without
  their check bits; this is how the manual has the correction tried.
- Until now the device's RAM was the first block (192 KiB), which has no
  check bits.

## Decision

1. **The device's RAM is the checked part of the third block**: 256 KiB
   at `0x2004_0000`, for the first stage, the kernel and the tasks. With
   the option bit off the same addresses are plain RAM, so the layout does
   not depend on it.
2. **The first stage clears the third block at every start** with the RAM
   controller, before it uses any RAM: after the power comes on the check
   bits fit nothing, and the first byte written would be reported. A hook
   at the start of the reset code (`dertos_clear`), assembly that uses no
   RAM, does it; every other program leaves the RAM as it is. The kernel is
   only ever started by the first stage, so its memory and that of the
   tasks are cleared too. It takes a cycle of the reset clock for each word,
   33 milliseconds by the numbers; not measured.
3. **Two wrong bits halt.** The same hook has the chip raise an NMI for
   them, which only a reset takes back. In the kernel the NMI is a
   hardware failure (ADR 0038); in the first stage it is a fault, unless
   the flash reports a place it cannot read (ADR 0037).
4. **One wrong bit is corrected, and nothing more.** The chip corrects what
   it reads and leaves the word in memory as it is, so a second wrong bit
   in the same word halts the system. Writing the word back, or counting
   such corrections, is left for later.
5. **The option bit is the product's** (SM-B22). The board does not refuse
   to start without it: the board on the desk is kept as delivered. That
   the correction is on is among the settings that every kernel entry
   compares with what they were at the start (ADR 0044): it is not turned
   off while the system runs without the system halting.
6. **A task can plant wrong bits in its own memory** to try it: the device
   `ram` is the controller's registers, and `dertos-qemu-ram` pauses the
   correction, writes the word with the bits changed, and turns it on
   again, in one piece of assembly that writes no other memory. It leaves
   the control as it found it: written on, it would have the chip check RAM
   whose check bits were never written (this was seen, below).

## Evidence

By hand, with the debug probe, the processor halted:

| What | Result |
|---|---|
| The third block cleared by the controller | zero, and nothing reported |
| One bit changed while the correction was paused, then read | the right value; reported, with the address |
| Two bits, then read | the value as stored; reported, with the address |
| A byte written into a word with two wrong bits | reported, with the address |
| The word with one wrong bit read again | reported again: the chip does not write it back |

`cargo xtask board corrected`, the scenario `ram`: with the option bit off,
the planted bit stays wrong and the task shows up a second late (that it
can tell). With it on, `schedule` runs as ever, the planted bit is
corrected, and two in another word halt the system with `hardware
failure`.

Every run of the device's suite, by hand with the option bit on: 21 of 22
as expected. In `ipc` seven kernel entries follow each other at 10 ms, and
the last line came at 11 ms. Measured in ticks of the kernel's clock, that
burst ends at tick 354 to 358 with the option bit off and 358 to 361 with
it on; up to 359 prints as 10 ms. The scenario passed two times in three
with the bit on.

The processor's cycle counter, which stands still while the debug probe
holds the processor, counted the kernel's own work per entry:

| Scenario | Longest entry, off / on | All entries, off / on |
|---|---|---|
| `ipc`, 27 entries | 13 356 / 15 011 | 287 517 / 323 768 |
| `schedule`, 14 | 10 854 / 12 015 | 139 588 / 154 654 |
| `budget`, 19 | 11 810 / 13 136 | 181 404 / 200 967 |

So the check costs 11 to 13 %, some 8 microseconds per entry at 160 MHz.
Printing a line at once instead of a character at a time was tried and
gained one or two ticks: the kernel's own work fills the burst, not the
printing.

Seen by mistake, while the library was written: the correction can be
turned on by software with the option bit off. The system then fell apart
at once, because nothing had written check bits. The library leaves the
control as it is.

## Consequences

- HAZ-08 is covered on the device for all memory of a system, kept twice or
  not, as far as the option bit is on: SM-P4 is met there.
- The device has 256 KiB of RAM for a system instead of 192 KiB; the first
  block is not used.
- Every start takes some 33 milliseconds longer.
- **A kernel entry takes 11 to 13 % longer** with the option bit on. On the
  desk the bit stays off, so `ipc` keeps its millisecond; a product that
  turns it on has to allow for the time (SM-B22).
- **Not covered**: three or more wrong bits in one word, which the check
  bits may take for one or none; a word that is never read, whose wrong
  bit waits for a second; the second RAM block, the backup RAM and what
  the debug probe reads; the emulated boards, which have no such RAM and
  keep relying on the values kept twice. The time from a wrong bit to its
  report is the time until the word is read.
- The kernel's values stay kept twice: that also catches a word written
  wrong, which the check bits fit.
