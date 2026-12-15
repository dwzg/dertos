# ADR 0046: HMAC-SHA-256 is part of the proven core

Date: 2026-12-15. Status: accepted and built. The task that keeps a device's key uses it (ADR 0047).

## TL;DR

Phase 7 begins with what a secret key is used for: HMAC-SHA-256, which proves that a message comes from whoever holds the key and has not been changed. It is in the proven core, 70 lines on top of the proven SHA-256 (ADR 0027), for a key of 32 bytes, which can be made ready once for many messages. Lean proves that it never fails and computes exactly what RFC 2104 defines, and checks that statement against a test case of RFC 4231. A second statement in the reference model is compared with the compiled code on every board. Next come a task that keeps the key and lends nobody else its bytes (ADR 0047), and Modbus RTU as the first industrial protocol, whose readings carry such a tag.

## ELI5

A seal on a letter that only the sender can press, because only the sender has the stamp, and that breaks if a word of the letter is changed. The stamp is a secret number; the seal is computed from the number and the letter. This step makes the computation, and proves that it is the one everybody else computes, so that a reader with the same number can check the seal.

## Context

- The key service of the security phase (6.5) was moved to Phase 7 by the
  user on 2026-12-07, to come with the first protocol (THR-07).
- The protocol was left for the user to choose; on 2026-12-15 the user
  let me choose. The board has no network, only a serial port to the
  computer it is plugged into. On a serial line, sensors speak Modbus RTU:
  a master asks, a slave answers with registers of 16 bits. Modbus has no
  security of its own. A tag of HMAC over what a sensor answers lets the
  master know that the reading came from the device and was not changed
  (IEC 62443's integrity of communication), without a protocol stack that
  the device cannot afford.
- The core already has SHA-256, proven (ADR 0027). HMAC is two hashes of
  it with a key.

## Decision

1. **HMAC-SHA-256 is in the core**, as `dertos_core::hmac::hmac(key,
   message)`, for the same reason as SHA-256: a few lines that everything
   secret will stand on, proven with the rest.
2. **The key has 32 bytes**, as long as the hash: the length that NIST
   SP 800-107 asks for at least, and one that never needs to be hashed
   first, so the core has one way and no branch for long keys. A shorter
   key is that key with zeros at its end, which is what RFC 2104 makes of
   it anyway; the four test cases of RFC 4231 with short keys are tests of
   the core.
3. **The message is a slice, taken one byte at a time** with the core's
   SHA-256. The block of the key is hashed by two loops, the key's bytes
   and then the pad's, so that the generated code has no branch inside a
   loop.
4. **A key can be made ready once**, as RFC 2104 suggests in its section
   4: `keyed(key)` hashes the key's block with each pad, and `mac(ready,
   message)` goes on from those two hashes, two blocks fewer for every
   message. `hmac(key, message)` is `mac(&keyed(key), message)`. A key
   made ready has private fields: `keyed` is the only way to one.
5. **Proven** (REQ-MAC-001): `keyed_spec`, `mac_spec` and `hmac_spec` in
   `proofs/DeRTOS/Proofs/Hmac.lean` say that they never fail and give the
   HMAC of `Spec/Hmac.lean` (eleven lines: the key filled up to a block,
   joined with each pad, two hashes). `hmac_jefe` checks that statement
   against the second case of RFC 4231, computed by Lean's kernel.
6. **Compared on the boards**: the reference model states HMAC once more
   from RFC 2104, with its own SHA-256 over whole messages, and `selftest`
   compares the two on 193 messages and keys.

## Evidence

- Host tests: RFC 4231 cases 1 to 5 (case 5 cut to 128 bits), and that a
  key of 32 bytes is used whole.
- Lean: eleven theorems; the whole build has them each resting on Lean's
  three axioms only.
- `selftest` on three emulated boards and the device: 3 046 903 cases (193
  more).
- The scenario `keys` uses it on every board (ADR 0047).

## Consequences

- HMAC can be used by a task without unsafe code: the core is a library
  that forbids it.
- The task that keeps a key, and where it lies, are ADR 0047. The
  protocol is the next step of Phase 7.
- Keys longer than a block, and other hashes, are not provided.
