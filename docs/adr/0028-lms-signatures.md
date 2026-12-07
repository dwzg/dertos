# ADR 0028: Signatures are LMS, checked in the proven core

Date: 2026-12-08. Status: accepted and built. Nothing on a device uses it yet.

## TL;DR

A release of DeRTOS will be signed with LMS, the hash-based signature of RFC 8554 (decided by the user on 2026-12-07, over Ed25519 from a library). Checking one needs nothing but SHA-256, which the core has (ADR 0027): about 200 lines of safe Rust without a dependency and without arithmetic on large numbers. Lean proves that the check never fails, whatever bytes it is given, and that it accepts a signature exactly if a statement of the RFC in 120 lines says it is valid. The RFC's own example is accepted, and a second statement in the model, which can also sign, is run against the compiled check on all three processors. What is signed, and by which tool, is the next step.

## ELI5

A wax seal that anyone can check and only the owner of the stamp can make. Most such seals rest on hard sums with enormous numbers. This one rests only on the fingerprint that DeRTOS already computes: the owner prepares many secret numbers, shows the world only a fingerprint of all of them together, and signs by revealing a few of the secrets, chosen by the fingerprint of what is signed. Checking is taking fingerprints again and again and comparing the last one. Each set of secrets signs one message, so the owner keeps count.

## Context

The checksum of an image notices a change that happens, not one that is
made on purpose (THR-06, ADR 0022). A signature does. The check of it
runs before anything else is trusted, so it belongs to what is proven,
and the core has no dependencies (ADR 0001).

Two schemes were put to the user. Ed25519 has signatures of 64 bytes and
a signer without state, but its check is arithmetic that this project
could not prove itself: it would come from a verified library, as a
dependency in the image, and it does not hold against quantum computers.
LMS has signatures of two to three kibibytes and a signer that must
count, but its check is a few hundred hashes. It is what current guidance
names for signing firmware (NIST SP 800-208), and a device in a plant
runs for longer than anyone can vouch for elliptic curves.

## Decision

1. **The signature is LMS** as RFC 8554 defines it, with SHA-256 and
   hashes of 32 bytes.
2. **One tree, no hierarchy.** A key signs as many messages as its tree
   has leaves: 32 at the least height, 33 million at the greatest. A
   release is rare. The hierarchy of the RFC (HSS) would be a second
   check around the first and is left out until someone needs it.
3. **One kind of one-time signature: LMOTS_SHA256_N32_W4**, which reads
   the hash of a message four bits at a time. A signature is 2188 bytes
   and 32 more for each level of the tree (2348 at height five), and a
   check takes some 550 hashes of one block, at most about a thousand.
   Reading eight bits at a time would halve the signature and take
   fifteen times as many hashes. A device that starts on a battery pays
   for hashes at every start and for flash once.
4. **All five heights of the RFC are accepted.** The height is part of
   the key, and whoever makes a key chooses it.
5. **It is written in the core**, on `sha256`: `lms::verify` takes a key,
   a message and a signature as bytes in memory and says yes or no. A
   key or signature of the wrong length or type is a no, not a failure.
6. **What is proven** (`proofs/DeRTOS/Proofs/Lms.lean`): `verify` fails
   for no bytes, and its answer is that of the specification. The
   specification (`proofs/DeRTOS/Spec/Lms.lean`) is written from
   sections 3 to 5 of the RFC with the RFC's names, over lists of bytes
   and natural numbers, and uses none of the generated code.
7. **The specification is checked by the RFC's example.** The tests of
   the core give `verify` the key, message and signature of test case 2
   of the RFC, which it accepts. As `verify` is proven to answer as the
   specification does, the specification accepts it too.
8. **A second statement in the model, from both sides.** The model
   computes what the top of the tree must be for a signature to be
   valid, in its own style and on its own SHA-256; the compiled core must
   accept exactly that, for every height, on the development machine and
   in `selftest` on all three processors. And the model signs: from the
   seed of the RFC's example it gives the RFC's key and, byte for byte,
   the RFC's signature, and the core accepts what it signs and nothing
   that differs from it in a bit.
9. **The tool that signs comes with what is signed** (the next step). The
   signer of the model is what it will call.

## What it costs

- **Flash for a signature**: 2.3 KiB with the smallest tree, 3 KiB with
  the largest.
- **Time and energy at a start**: some 550 blocks of SHA-256 for the
  signature, on top of hashing what is signed. On a real processor this
  is measured in the hardware phase.
- **A signer with state.** A leaf that signs twice gives its secret
  away. The tool that signs must count and must never lose its count;
  that is its main duty, and a duty of whoever keeps the key.
- **Proofs**: 800 lines for 200 lines of Rust, most of them about bytes
  taken into a hash in the order that the RFC writes them.
- **Tests that hash much run with the model**, not with the core: Miri
  runs the tests of the core, at about fifty blocks of SHA-256 a second.
  The core keeps the RFC's example and what needs no hash.

## What it does not do

- **It does not say that LMS is secure.** The proof is that the code
  computes what the RFC says. That nobody can make a signature without
  the secrets rests on SHA-256, as the RFC and its literature argue.
- **It does not resist a fault at the right instant.** The answer is one
  comparison, and a glitch of the supply or the clock that turns it over
  would make a bad signature good. That is for the first stage on a real
  board to deal with (hardware phase).
- **It keeps no time secret.** Everything it handles is public: a key
  for checking, a message, a signature.
- **It does not check the other parameters** that the RFC and SP 800-208
  have: other digit widths, hashes of 24 bytes, SHAKE, or HSS.
- **Kani does not check it**, as it does not check SHA-256.

## Consequences

- New requirement REQ-LMS-001, proven and tested. THR-06 names it.
- `selftest` checks 30 signatures more on every board.
- The model's SHA-256 takes a message in parts.
- Next: a list of the hashes of the images of a system, signed, and a
  first stage that checks it before the kernel starts.
