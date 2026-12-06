# Verification plan

## TL;DR

Proof for the core, model checking for the shell's arithmetic, tests on the development machine and on three emulated processors, and a traceability check that ties all of it to the requirements. One command, `cargo xtask ci`, runs everything.

## ELI5

Different checks for different parts: mathematics for the thinking part, trying every case for the small calculations, and practice runs for the part that touches hardware. A checklist makes sure nothing was skipped.

## Methods

| Method | Applies to | Tool | Run by |
|---|---|---|---|
| Proof | Kernel core (`dertos-core`) | Charon and Aeneas translate Rust to Lean 4; proofs in `proofs/` | `cargo xtask lean` |
| Model check | Pure functions of the shell; the core against its reference model, for small tables | Kani | `cargo xtask kani` |
| Undefined-behaviour check | Host tests of all crates | Miri | `cargo xtask miri` |
| Test | Everything that builds on the development machine | `cargo test`, including random inputs and event sequences against the reference model | `cargo xtask test` |
| Test on target | The whole kernel with its shell; the compiled core against its reference model | The scenarios in `boards/qemu` (`schedule`, `faults`, `selftest`), on QEMU machines for the three architectures; one expected output for all | `cargo xtask qemu` |
| Traceability | Requirements to code and evidence | `cargo xtask trace` | same |

`cargo xtask ci` runs all of them.

## How a proof is connected to the code

1. `cargo xtask extract` runs Charon and Aeneas on `dertos-core` and writes
   Lean definitions to `proofs/DeRTOS/Extracted/`. The files are checked in.
2. `cargo xtask extract-check` regenerates them and fails if they differ, so
   the proofs are always about the current code.
3. `proofs/DeRTOS/Spec/` states what each function must do, in plain Lean
   with no reference to the generated code.
4. `proofs/DeRTOS/Proofs/` proves that each generated function succeeds
   (no panic, no overflow, terminates) and returns what the specification
   says.
5. `proofs/DeRTOS/Audit.lean` is part of the build. It fails if any theorem
   depends on `sorry` or on an axiom outside the allowlist.

## What a reviewer needs to read

To accept a proven requirement, a reviewer reads the requirement, the
specification in `Spec/`, and the statement (not the proof) of the theorem
tagged `PROVES:` for it. Lean checks the rest.

## Proof ladder

See ADR 0002. Status per requirement is the output of `cargo xtask trace`.
