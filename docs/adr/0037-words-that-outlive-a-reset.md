# ADR 0037: Words that outlive a reset and a loss of power

Date: 2026-12-13. Status: accepted. Built on every board, tested on the
emulators and on the NUCLEO-U575ZI-Q.

## TL;DR

The first stage keeps two numbers: the oldest version that may start and
the version on trial (ADR 0030). It now keeps them in flash as a log of
records in two pages. Each record holds the two numbers, a number one
higher than the record before, and a checksum. The newest whole record
counts, a new one is written only when the numbers change, and a page is
erased only while the other holds the newest record. So a loss of power
at any moment leaves the old numbers or the new (REQ-BOOT-006). On the
device a flash driver writes the records. The words that a system leaves
for the first stage are now in the chip's backup registers, which keep
their contents through a reset. They lose them with the power, and then
the system has said nothing. Still open: a record cut off while it was
written can stop the first stage on the device when it is read, the
`update` scenario on the device, and protecting the flash against writes
by anything else.

## ELI5

The device's first program has to remember two numbers even if the power
goes off while it is writing them down. So it never rubs out what it
wrote last: it writes the new numbers on the next free line with a check
mark that only fits them, and next time it reads the newest line whose
check mark fits. When the sheet is full it starts a fresh sheet, but
only after the last good line is safely on the old sheet. The notes that
a running system leaves for the first program go on a little whiteboard
that survives a restart but not a power cut. Losing those notes is
harmless.

## Context

- REQ-BOOT-005 asks the first stage to replace what it keeps as a whole
  or not at all. On the emulators it wrote two words of plain memory one
  after the other, and the emulators lose no power (ADR 0030). On the
  device its writes did nothing: flash is not written by a store
  (ADR 0032). So no version was remembered there, and REQ-UPD-002 (no way
  back) did not hold on the device.
- The flash of the STM32U575 (RM0456, the vendor's device header): two
  banks of 1 MiB, erased a page of 8 KiB at a time, written 16 bytes at a
  time into a place that is erased, through a controller that is locked
  after reset and unlocked by two keys. A second key sequence while it is
  unlocked locks it until the next reset; seen on the chip.
- A place of 16 bytes that the debug probe has written with 0xFF, which
  is what erased flash reads as, cannot be written again until its page
  is erased: the controller reports a programming error. The probe does
  this to every byte of a page of the hex file that the file leaves out
  or gives as 0xFF. Seen on the chip on 2026-12-13.
- The instruction cache holds flash as it was read. The probe read the
  old bytes through it after a write, until the cache was emptied. The
  first stage runs with the cache off; the kernel image turns it on.
- The words that a system leaves (wanted, good, on trial, and the count
  of starts that the scenario `update` uses) need to outlive a reset, not
  a loss of power: if they are lost, the system has said nothing, and the
  first stage keeps what it kept (ADR 0030). The chip's backup registers
  do exactly that and are written by a store. On the board the supply of
  the backup domain is that of the chip.

## Decisions

1. **What the first stage keeps is a log of records in two pages**
   (`dertos_boot::pages`, REQ-BOOT-006). A record is four words: the two
   numbers, a number one higher than that of the record before, and the
   CRC-32C of the three (the checksum of the proven core). The newest
   whole record counts; with none, both numbers are zero, as on a new
   device. A record goes into the first place after the newest that
   reads as erased; when the page has no room left, the other page is
   erased and the record is the first in it. Until then the newest record
   is in the full page, so an erase that is cut off loses nothing.
2. **A record is written only when what is kept changes.** A start that
   changes nothing writes nothing. A page holds 512 records on the
   device; with the flash's 10 000 erase cycles a page outlasts five
   million changes, and a change comes with an update.
3. **Every record is read back.** One that does not read as written is
   passed over and the next place is tried; with none left, the other
   page is erased. This covers the places that the probe has written with
   0xFF, and flash that wears out. A test cuts the power in every write
   and every erase of a long series, in four ways each (nothing written,
   part of the record, all but the checksum, anything), also on pages
   that take nothing until erased: the next start reads the old numbers
   or the new, and keeping goes on.
4. **The same code on every board.** The first stage of the emulated
   boards keeps its words the same way, in plain memory (two pages of
   2 KiB; the emulators erase by writing ones). The first stage has 8 KiB
   on every board: two pages of the emulators, one of the device. The
   pages where it keeps its words are those between itself and the list
   of the first place: one page of the emulators, two of the device.
5. **A flash driver on the device** (`boards/qemu/update/src/flash.rs`):
   erase a page, write 16 bytes; unlock only if locked, clear the last
   report, wait, lock again. What the controller reports is not looked
   at: reading back is the check (decision 3).
6. **The words that a system leaves are in the backup registers on the
   device**: the device `words` is the first 32 bytes of them. The first
   stage enables the backup domain before it reads them
   (`nucleo::backup`), and the kernel image's set-up does the same for
   the real-time clock. On the emulators the words stay in the first page
   of the second place.
7. **`cargo xtask board` starts every run from a new device's flash.**
   The hex file covers the pages where the first stage keeps its words
   and the whole head of the second place with 0xFF, which the probe
   erases and writes; so no record and no list of an earlier run is
   there, and the first stage's first record goes into the other page
   after the read-back of decision 3. It used to write zeros there.

## Consequences

- On the device the first stage remembers the oldest version that may
  start, so no way back (REQ-UPD-002) holds there now for systems that
  start through it. The scenarios show it at every run: the first start
  writes one record.
- **A record cut off while it was written can stop the first stage on the
  device.** The flash keeps a code for every 16 bytes; a place whose
  writing was cut off can fail it, and reading it raises a fault that the
  first stage does not handle: it waits for ever, and every later start
  does the same. The chance is that of losing power in the tenth of a
  millisecond that a record takes, at a start that changes what is kept.
  Handling the fault (pass over the place, as ST's own emulation of
  EEPROM does) is open; a watchdog does not help, the next start reads
  the same place.
- A bit that changes in the newest record makes it not whole, and the
  record before counts: an older pair of numbers, which can let the
  system of the version before start again. Nothing notices.
- Nothing but the first stage is meant to write these pages, and nothing
  enforces it on the device: the kernel image could, and the debug port
  is open. Write protection is an option byte of the chip (ADR 0032).
- The scenario `update` does not run on the device yet: its task writes
  the list of the new system into flash, which needs the flash driver in
  a task.
- The flash driver is shell code that runs on the device alone, tested by
  the runs of `cargo xtask board`, by hand; the log is host code with the
  tests of decision 3.
