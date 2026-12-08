# ADR 0030: Which of two systems starts is decided in the proven core

Date: 2026-12-08. Status: accepted. The decision is built and proven; the first stage does not call it yet.

## TL;DR

A device gets two places for a system, so that a new one can be written while the old one runs untouched. Every system has a version, and the first stage keeps two numbers: the oldest version that may start, and the version it has started on trial. A new system starts once, on trial, when the running one asks for it. If it then says that it runs well, nothing older ever starts again; if it says nothing, the system before it starts at the next start. The whole decision is one function of the core, `update::start`, with no loop. Lean proves that it never fails, that it only starts a system that is there and not older than allowed, that the oldest allowed version never falls, and that while one of the two systems may start, one is started, at this start and at the next. So a power failure at any moment leaves a device that starts. What is not built yet: the version in the signed list, the first stage with two places, and writing flash.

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
   images, which will follow with the first stage for two places.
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
   system may start, one starts, and one may start at the next start too;
   a system is on trial only if it was asked for, is newer than `least`
   and is the one that starts, and one that is asked for and may be tried
   is tried; after a trial that went well nothing older starts; without
   one, and with nothing to try, the system that was settled on starts
   and what is kept is as if nothing had been tried.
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

## What it costs

- **A release is built twice**, once for each place, and signed twice.
- **Half the flash holds the other system.**
- **Both places are checked at every start**, so a start hashes twice as
  much as with one place (ADR 0029). A first stage could check the other
  place only when it is asked to try it; that is left until a start is
  measured on a real processor.
- **A trial that is cut short counts as one that failed.** The power
  fails during a trial, or at the start after it before the first stage
  has written what it keeps: the old system starts, and has to ask again.

## What it does not do

- **Nothing calls it yet.** The version in the list, the first stage
  with two places, and the words in flash are the next step.
- **It does not write flash.** Replacing what is kept as a whole or not
  at all needs two copies and a way to tell which is whole, on real flash
  (hardware phase).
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
- Next: the list gets a version, the first stage two places and the
  words it keeps, and the emulated boards run an update, a trial that
  fails and an old system that is refused.
