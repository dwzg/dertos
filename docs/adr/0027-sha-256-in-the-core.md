# ADR 0027: SHA-256 is part of the proven core

Date: 2026-12-07. Status: accepted and built. Nothing on a device uses it yet.

## TL;DR

A signature, a list of the images that belong to a release and a key that is used without being shown all stand on a hash. DeRTOS has its own SHA-256, in the proven core: about 150 lines of safe Rust without a dependency. Lean proves that it never fails and that it computes exactly what a statement of FIPS 180-4 in 110 lines says, and checks that statement against the first example of the standard. A second statement, made differently, is compared with the compiled code on all three processors. This is the first step of the security phase; what is signed, and how, is decided next.

## ELI5

A fingerprint of a book: a short row of letters that changes completely when a single comma in the book changes, and that nobody knows how to fake. Whoever wants to know that a book is the one that was printed compares fingerprints instead of reading both books. Everything that comes later, seals and keys, relies on the fingerprint being computed correctly, so this is the part that is proven first.

## Context

The checksum of an image (ADR 0022) notices a change that happens. It
does not notice one that is made on purpose: whoever writes an image
writes the checksum that fits (THR-06). A signature closes that gap, and
every signature signs a hash. Keys that one task uses for others (THR-07)
need a hash as well.

The core has no dependencies (ADR 0001), and what runs before the first
task belongs to the part of DeRTOS that is proven.

## Decision

1. **The hash is SHA-256**, as FIPS 180-4 defines it: what every tool
   computes, what the signature schemes for firmware are defined with, and
   small enough to prove.
2. **It is written here, in the core**, not taken from a library. It is
   150 lines without arithmetic on large numbers, and a library would be
   the first dependency of the core and code that is not proven with it.
3. **A hash is taken one byte at a time**, as the checksum is: the hash of
   no bytes, one byte further, and finish. A caller reads its bytes
   however it must (a board reads flash with volatile reads) and needs no
   buffer for a message. The padding at the end is nothing special: more
   bytes, taken the same way.
4. **The count of bytes wraps.** It is a number of 64 bits and nothing in
   the core may fail (REQ-KRN-001), so it starts again at zero after 2^64
   bytes. The standard defines the hash of fewer than 2^61 bytes, and for
   those the count is right.
5. **What is proven** (`proofs/DeRTOS/Proofs/Sha256.lean`): no function
   fails, and the hash that is finished after any bytes is SHA-256 of
   those bytes as the specification states it. The specification
   (`proofs/DeRTOS/Spec/Sha256.lean`) is written from the standard, over
   lists and bit vectors, and uses none of the generated code.
6. **The specification is checked too**, as far as that goes: Lean computes
   with it the hash of the three bytes "abc" and finds the one that the
   standard prints. A wrong constant or a wrong rotation in the
   specification would give another.
7. **A second statement in the model**, made differently where it can be:
   the whole message at once, its constants computed from the roots of
   the first primes instead of written down, sixteen words of schedule
   instead of 64, the choosing functions in their other form. The compiled
   core is compared with it on messages of every length up to three
   blocks, on the development machine and in the scenario `selftest` on
   all three processors.

## What it costs

- **Trust in three more lines of Aeneas's library**: its statements of
  `wrapping_add` for 32 and 64 bits and of `rotate_right`, each an
  addition or a rotation of bit vectors. `cargo xtask core-surface` lists
  them.
- **Memory while a block is hashed**: 256 bytes for the schedule, on the
  stack of whoever calls. Sixteen words would do, at the price of a proof
  that is harder to read. An unfinished hash is 104 bytes.
- **No kernel image grows**: the kernel does not call it.
- **Proofs**: 580 lines for 150 lines of Rust.

## What it does not do

- **It is not protected against an attacker who measures** time or power.
  It has no branch and no table that depends on the bytes hashed, but
  nothing checks that the compiler keeps it so. What is hashed so far is
  public (images) or will be in the memory of one task (keys, THR-07).
- **Kani does not check it.** The comparison of the core with the model
  for a single block did not finish in ten minutes. The proof and the
  tests on three processors stand in its place.
- **Nothing proves that SHA-256 is a good hash.** That two messages with
  the same hash cannot be found is what the world believes of it, and
  what the signature will rest on.
- **Speed is not looked at.** On a real processor it is measured in the
  hardware phase, when it is known how many bytes are hashed at a start.

## Consequences

- New requirement REQ-SHA-001, proven and tested. THR-06 names it.
- `selftest` compares 193 more cases on every board.
- The next steps of the security phase build on it: what a signature
  covers and which scheme checks it.
