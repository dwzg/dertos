# ADR 0002: Verification with Lean 4 (Aeneas) and Kani

Date: 2026-12-06. Status: accepted.

## TL;DR

The core is translated from Rust to Lean 4 by Aeneas and proven there. The shell's arithmetic is model-checked with Kani. Verus was the fallback and was not needed.

## ELI5

Testing is trying a lock with a hundred keys. Proving is showing, from how the lock is built, that no wrong key can ever open it. We prove the thinking part, and for the small calculations next to the hardware a tool tries every possible key.

## Context

Candidates were: Lean 4 through Aeneas; Verus (SMT-based, proofs inline in
Rust, handles unsafe code); and a hand-written Lean model linked to the Rust
code only by testing.

## Decision

- The core is translated to Lean 4 with Charon and Aeneas and proven against
  an abstract Lean specification.
- The shell is model-checked with Kani.
- Verus is the fallback if Aeneas turns out not to handle kernel-shaped code.

## Why

Lean proofs are checked by a small proof kernel rather than trusted to an SMT
solver, the specification is ordinary mathematics that a reviewer can read
without reading Rust, and the proofs are about the code that ships rather
than about a model of it. Kani covers what Aeneas cannot: unsafe code and
bit-level register arithmetic.

## What the proofs establish, in order

1. No panics, no overflow, termination.
2. Every kernel step preserves the kernel state invariant.
3. The core refines the abstract specification.
4. Isolation and integrity between tasks.
5. Timing and energy: never sleep past a deadline, never violate a declared
   wake-latency limit.

Each phase adds the rungs for the code it introduces. What is trusted rather
than proven is listed in `docs/verification/trusted-base.md`.
