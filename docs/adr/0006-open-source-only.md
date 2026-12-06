# ADR 0006: Open-source and free technology only

Date: 2026-12-06. Status: accepted.

## Decision

Every tool, library and dependency DeRTOS needs has an open-source licence
and costs nothing. DeRTOS itself is licensed `Apache-2.0 OR MIT`.

## Consequences

- The compiler is upstream `rustc` at a pinned version. Ferrocene, the
  safety-qualified Rust compiler, is not used because its qualified binaries
  are a paid product. An adopter who needs one can switch without changing
  code.
- All checks run locally through `cargo xtask ci`. A hosted CI service may
  call that command but nothing may depend on one.
- Hardware must work with open debug tools (probe-rs or OpenOCD) and must
  not need a vendor IDE or closed binary blobs.
- The kernel core has no dependencies at all. Other crates keep theirs few.

## Current tool set

Rust, Lean 4, Mathlib, Charon and Aeneas, Kani and CBMC, Miri, QEMU. Versions
are pinned in `docs/verification/tools.md`.
