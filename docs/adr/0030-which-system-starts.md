# ADR 0030: Which of two systems starts is decided in the proven core

Date: 2026-12-08. Status: accepted and built, on the emulated boards. Writing real flash, and what protects the words that are kept, wait for a real board.

## TL;DR

A device gets two places for a system, so that a new one can be written while the old one runs untouched. Every system has a version, and the first stage keeps two numbers: the oldest version that may start, and the version it has started on trial. A new system starts once, on trial, when the running one asks for it. If it then says that it runs well, nothing older ever starts again; if it says nothing, the system before it starts at the next start. The whole decision is one function of the core, `update::start`, with no loop. Lean proves that it never fails, that it only starts a system that is there and not older than allowed, that the oldest allowed version never falls, and that while one of the two systems may start, one is started, at this start and at the next. So a power failure at any moment leaves a device that starts. The first stage of the emulated boards checks both places and calls the decision, and one run on each of the three boards goes through an update: asked for, tried and not called good, tried again, settled on, and an old system asked for and refused. Open: nothing writes a whole system into a place yet, and the words are plain memory in an emulator.

## ELI5

A workshop keeps two machines: the one that works and a place for a new one. A new machine is switched on once, for a test, and only when the foreman asks. If it reports "I work", the old one is scrapped for good, and nobody can sneak it back in. If it reports nothing, the old one is switched on again next morning as if nothing had happened. Whatever happens, even if the lights go out in the middle, next morning one working machine is switched on. The rule for which one is written down so exactly that a computer has checked it can never choose wrongly.

## Context

A first stage starts only a signed system (ADR 0029), but any signed
system: an old release with a known weakness has a valid signature for
ever (THR-06). And a device in a plant is updated where it is, by a
system that must keep running while the new one arrives, and must still
start if the new one is bad or the power fails halfway.

Two ways are common. One place to run from and one to receive in, with
the first stage copying the new system over the old: every system is
linked for the same addresses, but the first stage must write flash, and
going back to the old system needs a swap that survives a power failure
at every block. Or two places to run from, with each system linked for
its place: the first stage writes nothing but a few words, and the old
system is simply still there.

## Decision

1. **Two places, and a system is built for its place.** A system of
   DeRTOS is static: its kernel and tasks are linked at fixed addresses
   and its tables name them. So a release is built once for each place,
   and a device is sent the one for the place that it does not run from.
   The first stage copies nothing.
2. **A version is part of what is signed**: a number in the list of the
   images, after the number of images. The description of a system gives
   it (`version`), and it is 1 if the description gives none.
3. **The first stage keeps two numbers** (`Kept`), which nothing else
   can write: `least`, the oldest version that may start, and `trial`,
   the version that it has started on trial, or zero.
4. **The system leaves two numbers** (`Said`) where the first stage
   reads them at the next start: `wanted`, a version to try, and `good`,
   a version that it has found to run well. The first stage takes them
   back at every start, so each counts once.
5. **The decision at a start**, in this order:
   - A trial is over. If the version on trial is newer than `least`,
     `good` names it, and a system of it is still there, `least` becomes
     that version.
   - If `wanted` is newer than `least` and a system of that version is
     there, it starts, and is on trial.
   - Otherwise the system of version `least` starts: the one that was
     settled on last. After a trial that nobody called good, that is the
     system before it.
   - If no system of version `least` is there, because the device is new
     or that system is gone, the newer of the systems that may start is
     started and settled on: its version is `least` from now on.
6. **It is a function of the core**, `update::start`: four numbers and
   the versions of the valid systems in the two places go in, the place
   to start and the two numbers to keep come out. Whether a place holds
   a valid system is the first stage's check (ADR 0029), and comes before.
7. **What is proven** (`proofs/DeRTOS/Proofs/Update.lean`, against
   `Spec/Update.lean`): `start` never fails; what starts is in one of the
   two places and not older than `least` after the start; `least` never
   falls, and rises only to the version of a system that is there; if a
   system may start, one starts, and the place it was started from holds
   one that may start at the next start too, whatever has become of the
   other place; a system is on trial only if it was asked for, is newer
   than `least` and is the one that starts. And the decision itself, case
   by case, with `least` as the trial before has left it: a system that is
   asked for starts on trial and `least` stays; otherwise the system of
   version `least` starts if it is there, and `least` stays; otherwise the
   newest system starts, the first if both are of one version, and its
   version becomes `least`; or none starts. The last three were added
   after the proof audit of 2026-12-08: what was proven before did not
   rule out a decision that settled on a system that was asked for
   without trying it (`docs/verification/proof-audit.md`).
8. **A second statement in the model**, in another style, is compared
   with the compiled core by Kani for all values, and by enumeration on
   the development machine and in `selftest` on all three processors.

## Why a power failure does no harm

The proofs are about one start, for any numbers that the system may have
left. A device is between two starts in one of few states: the first
stage has replaced what it keeps or it has not, and the system has left
whatever it has left. If the first stage replaces `Kept` as a whole or
not at all, every one of these states is one that the proofs cover, and
the next start starts a system that is there and not older than allowed.
The system that runs writes only the other place, so the place it was
started from still holds a system that may start.

The first stage reads what it keeps and what the system left, takes back
what the system left, then replaces what it keeps, then starts the
system. If the power fails between the second and the third, what the
system left is lost and what is kept is as before: a trial that had gone
well counts as one that nobody called good, and a version that was
wanted is not tried. In both cases the system that was settled on starts
and can ask again. The other order would lose nothing, but a version
could then be called good by the system that asked for its trial, before
it had run once. As it is, whoever calls the version on trial good has
run after the trial began, and so is the system on trial.

## The first stage with two places

- **A place is half of the flash.** Its first 16 KiB are four pages, and
  the system follows. The last page holds the list of the images and its
  signature. Of the other three, the first place has the first stage in
  two (5.2 KiB of 8) and the two words that it keeps in the third; the
  second place has the words that a system leaves in its first page.
  (Since ADR 0037 the first stage has 8 KiB on every board and keeps its
  words as records in the pages up to the list; on the device the words
  that a system leaves are in the chip's backup registers.)
- **An image must lie in the place of its list.** A signed list that is
  copied to the other place names images that are not there, and is a
  bad list: one system is not found twice.
- **The first stage** (`first` of a board) checks both places with the
  check of ADR 0029, and `dertos_boot::start` does the rest without
  unsafe code: it calls the core, takes back what the system left, writes
  what is kept, and gives the address of the kernel or the two reasons.
  A board gives it the words through four functions (`Words`).
- **No system starts**: one line, `no system: ` and then why not the
  first place and why not the second: `bad signature`, `bad list`,
  `bad image`, or `old system` for a system that is whole and too old.
- **A system speaks through a library** (`dertos-qemu-update`): which
  version is on trial, `want` and `good`. A task has the words as a
  device of the machine, so the description of a system says which task
  speaks for it, and memory protection keeps every other task out.
- **The emulated boards start again** when a system ends that has left a
  word or was on trial, as a watchdog or an update task would reset a
  device. Memory keeps what it holds.

## What shows that it works

- **Proofs** of the decision, and its second statement in the model
  (above).
- **Tests of `dertos_boot::start`** on the development machine: an
  update from a new device to a settled system; a trial that is not
  called good; a word that is left before the trial began, with a power
  failure before the first stage has written, counts for nothing; the
  reasons when nothing starts.
- **The scenario `update`**, one run on each of the three boards with
  the same output. The old release, version 1, is in the first place. The
  images of version 2 are in the second, without a list, so that the
  place holds no system. Six starts follow: version 1 installs the list
  and asks (since ADR 0037 it asks the first stage to install it, which
  writes the list at the next start); version 2 runs on trial and says nothing; version 1 runs
  again and asks again; version 2 runs on trial and says that it runs
  well; version 2 runs as the settled system and asks for version 1, as a
  system that was taken over might; version 2 runs all the same.
- **The run `misplaced`**: the signed list of the system in the second
  place, put where the list of the first place belongs, is a bad list.
- **Three seeded faults**, each of which must make a board fail: images
  taken from outside the place, words of the system not taken back, the
  version on trial not kept.
- **Bits changed in running systems** (`cargo xtask inject`, ADR 0023),
  as before: each of 225 bits changed in a kernel image, in the image of
  a task, and in a list or its signature keeps the system from starting.
  A bit in the trailer of an image, which no list covers, is found by the
  kernel's checksum and not by the first stage. Of 225 bits in the image
  of the first stage, 48 end in a refusal or a fault, 122 change
  nothing, 52 hang and 3 end otherwise; nothing checks the first stage,
  and this is reported, not required.

## What it costs

- **A release is built twice**, once for each place, and signed twice.
- **Half the flash holds the other system.**
- **Both places are checked at every start**, so a start hashes twice as
  much as with one place (ADR 0029). The first stage is 5.2 KiB (4.5
  before), with 1.6 KiB of stack as before. A first stage could check the other
  place only when it is asked to try it; that is left until a start is
  measured on a real processor.
- **A trial that is cut short counts as one that failed.** The power
  fails during a trial, or at the start after it before the first stage
  has written what it keeps: the old system starts, and has to ask again.

## What it does not do

- **Nothing installs a whole system yet.** In the scenario the emulator
  has put the images of the new system into the second place, and the
  task writes only the list and its signature, which is the last step of
  an installation: before it the place holds no system. Receiving a
  system and writing it comes with the first protocol (Phase 7) and a
  flash driver (hardware phase). (Since ADR 0037 no task writes flash:
  the task asks, and the first stage writes the list.)
- **It does not write flash.** On the emulated boards the words are
  plain memory, written a word at a time. Replacing what is kept as a
  whole or not at all needs two copies and a way to tell which is whole,
  on real flash (hardware phase). Done since: ADR 0037 keeps them as a
  log of records with a number and a checksum in two pages, on every
  board, and writes them with a flash driver on the device.
- **Nothing protects the words that the first stage keeps** in an
  emulator. On a device they must be writable by the first stage only,
  like the first stage itself (ADR 0029). A bit that changes in them is
  not noticed: a higher version locks every system out, a lower one lets
  an old system back.
- **A system of the other place is not refused for its place.** A list
  says where its images are, and they must lie in the place of the list;
  nothing else ties a release to a place.
- **A system on trial that hangs is not ended by this.** The decision is
  made at a start, and something must cause one: a watchdog (HAZ-12).
- **It trusts the system on trial to judge itself.** A system that calls
  itself good is settled on. What "runs well" means is the product's: it
  should mean that the system can receive the next update.
- **It does not hide a system from the one that runs.** A system that is
  taken over can ask for a trial of any newer signed system that it can
  write into the other place, and can call the system on trial good if it
  is that system. It cannot lower `least`, and cannot make anything start
  that is not signed.
- **A new device settles on the newest system it finds.** With `least`
  at zero and two signed systems, the newer one starts, without a trial.
- **Versions are 32 bits, and zero means none.** A system of version
  zero can start but cannot be tried or called good.

## Consequences

- New requirements REQ-UPD-001 to REQ-UPD-004, proven, model-checked and
  tested. THR-06 names them.
- `selftest` compares 22500 cases more on every board.
- REQ-BOOT-005 for the first stage with two places; REQ-BOOT-001 to
  REQ-BOOT-003 speak of places and of the version in the list.
- A list is 648 bytes (644 before). The layout of ADR 0029 is replaced
  by the one above, and a refusal is the one line above.
- The scenarios run without a system in the second place, as a new
  device: the first stage settles on the one system that it finds.
