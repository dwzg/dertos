# ADR 0006: Open-source and free technology only

Date: 2026-12-06. Status: accepted. The licence of DeRTOS itself was
confirmed as final on 2026-12-07.

## TL;DR

Every tool and dependency is open source and free of charge. The compiler is upstream `rustc` at a pinned version; whoever needs the certificate of a qualified compiler can switch to one without changing code. DeRTOS itself is under `Apache-2.0 OR MIT`, whichever its user prefers.

## ELI5

We only use tools that anyone can pick up for free and look inside. Then anybody can rebuild and re-check everything we did, without buying something or trusting a sealed box.

## Decision

Every tool, library and dependency DeRTOS needs has an open-source licence
and costs nothing. DeRTOS itself is licensed `Apache-2.0 OR MIT`: whoever
uses it chooses one of the two.

## Consequences

- The compiler is upstream `rustc` at a pinned version. Ferrocene, the
  safety-qualified Rust toolchain, is open source itself, but its qualified
  binaries and its certificate are a paid product, and DeRTOS does not need
  them. An adopter who needs them can switch without changing code
  (ADR 0008). Since ADR 0033 a product may buy the qualification of an
  open-source tool for its certification; the tools of development and
  of the checks stay free.
- `cargo xtask deny` enforces this for Rust dependencies: only the licences
  listed in `deny.toml`, only crates.io as a source.
- All checks run locally through `cargo xtask ci`. A hosted CI service may
  call that command but nothing may depend on one.
- Hardware must work with open debug tools (probe-rs or OpenOCD) and must
  not need a vendor IDE or closed binary blobs.
- The kernel core has no dependencies at all. Other crates keep theirs few.
- Two licences give an adopter the choice: Apache-2.0 comes with an
  explicit patent licence from every contributor, and MIT is short and can
  be combined with code under GPLv2 only. This is the usual choice for
  Rust libraries for embedded systems. Apache-2.0 alone would make its
  patent terms hold for every user, at the price of that combination; MIT
  alone has no patent terms at all. Neither was chosen.
- A contribution is taken under both licences, as the README says.

## Current tool set

Rust, Lean 4, Mathlib, Charon and Aeneas, Kani and CBMC, Miri, QEMU,
cargo-deny, cargo-llvm-cov, cargo-mutants. Versions
are pinned in `docs/verification/tools.md`.
