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
the system has said nothing. No task writes flash any more: a system that
has received a new one asks, and at the next start the first stage writes
its list into the second place (REQ-BOOT-007). The scenario `update`, six
starts in one run, now runs on the device too. What a loss of power
leaves half written may be a place that the flash cannot read, which the
chip reports by an interrupt that cannot be held back: the first stage
takes it and goes on (REQ-BOOT-008), tried on the device with writes that
were cut off. Still open: protecting the flash against writes by anything
else.

## ELI5

The device's first program has to remember two numbers even if the power
goes off while it is writing them down. So it never rubs out what it
wrote last: it writes the new numbers on the next free line with a check
mark that only fits them, and next time it reads the newest line whose
check mark fits. When the sheet is full it starts a fresh sheet, but
only after the last good line is safely on the old sheet. The notes that
a running system leaves for the first program go on a little whiteboard
that survives a restart but not a power cut. Losing those notes is
harmless. Only the first program writes into the device's long-term
memory; a running system can only ask it to.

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
- The controller erases whatever page it is told to. Its registers can
  be given to a task as a device, and memory protection then keeps the
  task's stores to the flash within its regions, but not its erasing:
  that is a page number written to a register. A task that had the
  controller could erase the first stage and the pages where it keeps its
  words, and so let an old system start (THR-06). The chip protects pages
  only by option bytes (write protection) or TrustZone.
- The flash keeps a code for every 16 bytes: it corrects one wrong bit,
  and detects two, which raises the processor's non-maskable interrupt
  (NMI). Seen on the chip on 2026-12-14, with a program that resets it at
  a swept moment of a write (500 writes):
  - A write that is cut off early leaves nothing, late the whole record,
    and in between, for some ten microseconds, words of which a part is
    written.
  - Between a third and a half of those places fail the code. Each read of one raises one
    NMI; when the handler has cleared the report, the read goes on with
    some value, not always the same one.
  - The others look like one wrong bit. They are "corrected", in some
    cases to a word with a bit that nobody wrote, and nothing is raised.
  - The controller keeps the first report, with its address, until it is
    cleared. While the report of a *corrected* bit stands, a place that
    cannot be read raises no NMI at all.
- In the scenario `update` a task wrote the list of the received system
  into the second place, through a device `update` that was the whole
  head of that place (ADR 0030): plain memory on the emulators.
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
7. **No task writes flash; the first stage installs when asked**
   (REQ-BOOT-007). A fifth word is a request: `install` sets it, and at
   the next start, before it checks the places, the first stage copies
   the list and its signature from the page where the system received
   them (the second of the second place) to the page where it looks for
   the list of that place, erasing it first, and takes the request back.
   A start that a reset cuts off leaves the request, and the next one
   writes the list again. A loss of power takes the backup registers and
   the request with them: the place then holds no system, the other one
   starts, and a system has to ask again. The device
   `update` is gone: the task of the scenario has the words alone. What a
   task receives must still get to where the first stage installs it from;
   for a whole system that is Phase 7's (a page of memory that outlives a
   reset is one way).
8. **The first stage goes on after a place that cannot be read**
   (REQ-BOOT-008). The vector table has an entry of its own for the NMI,
   `dertos_nmi`, which is the fault entry unless the program has a
   handler (`PROVIDE` in the linker script). Only the first stage of the
   device has one: it clears the report and goes on if the place lies
   after the first stage itself, and stops as for any fault if not, or if
   the NMI has another cause. What it read there needs no mark: a record
   has its checksum, a list its signature and an image its digest. That
   covers the list of the second place too, whose writing can be cut off
   like a record's.
9. **Before it starts a system the first stage clears the report of a
   corrected bit.** Otherwise one record that was cut off and never erased
   would leave the system, at every start, with a flash that does not
   report what it cannot read.
10. **`cargo xtask board cut` makes such a place and starts the first
   stage on it.** A program in the RAM of the device (`cut`) writes a
   record with the driver of the first stage while a timer runs, which
   resets the chip. It tries again, a little later each time, until the
   flash reports the first place of the pages as unreadable, a thousand
   times in a row (ADR 0038). Then the scenario `schedule` must run as ever.
11. **`cargo xtask board` starts every run from a new device's flash.**
   The hex file covers the pages where the first stage keeps its words
   and the whole head of the second place with 0xFF, which the probe
   erases and writes; so no record and no list of an earlier run is
   there, and the first stage's first record goes into the other page
   after the read-back of decision 3. It used to write zeros there. It
   also writes zeros into the words in the backup registers, as a device
   has after a loss of power. For `update` it puts the received system's
   images into the second place and its list into the page it is
   installed from, and tells the probe to go on through resets.

## Consequences

- On the device the first stage remembers the oldest version that may
  start, so no way back (REQ-UPD-002) holds there now for systems that
  start through it. The scenarios show it at every run: the first start
  writes one record.
- A record or a list cut off while it was written no longer stops the
  first stage. Without the handler the run `cut` hangs in the NMI, at
  that start and at every later one; a watchdog would not have helped.
  With a list that was cut off, and for decision 9, this was tried by
  hand and not made a run. That nothing starts when the place is in the
  first stage itself was read in the code and not tried.
- A reset in the middle of a write stands in for a loss of power. What a
  falling supply does to the flash is not shown, and neither is an erase
  that is cut off.
- On the device one bit that changes in a record is corrected. Two make
  the newest record not whole, and the record before counts: an older
  pair of numbers, which can let the system of the version before start
  again. Nothing notices. The emulated boards correct nothing.
- A place that cannot be read while a system runs halts that system
  (ADR 0038).
- A place whose writing was cut off can be reported at one read and be
  corrected at the next (ADR 0038). So a record that was cut off at the
  very end of its writing might read as whole at one start and not at the
  next, and the numbers would go back to the older ones. This was not
  seen. Writing the newest record again after a loss of power would help.
- Nothing but the first stage is meant to write flash, and on the device
  nothing but memory protection enforces it: the kernel image could, and
  the debug port is open. Write protection is an option byte of the chip
  (ADR 0032).
- The scenario `update` runs on the device as on the emulators: sixteen
  scenarios run there. Each install erases a page of the second place and
  writes about 180 records.
- The flash driver is shell code that runs on the device alone, tested by
  the runs of `cargo xtask board`, by hand; the log is host code with the
  tests of decision 3.
