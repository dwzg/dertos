# ADR 0008: Compiler strategy

Date: 2026-12-06. Status: accepted. ADR 0031 adds to it: the project
qualifies its tools for its own use, in three steps.

## TL;DR

DeRTOS is built with upstream `rustc` at a pinned version and uses stable Rust only, so a product that needs a qualified compiler can build the same code with Ferrocene. The proofs are about the code before the compiler's back end runs; that gap is narrowed by comparing the compiled core with a reference model on every target, not by trusting the compiler. What the comparison shows and what it does not is in `docs/verification/compiler.md`.

## ELI5

A compiler turns what we wrote into what the chip runs. We proved that what we wrote is right, but a compiler can make mistakes too. So after compiling we quiz the result with a few hundred thousand questions whose answers we know, on each kind of chip. And we only write Rust that the specially certified compiler understands as well, so anyone who needs that certificate can use it.

## Context

A compiler for safety-related software is a tool whose failure can put a
fault into the product without anyone noticing (IEC 61508-3 clause 7.4.4
deals with such tools). There are two ways to answer that: use a compiler
that has been qualified, or show by other means that the output is right.

Ferrocene is a Rust toolchain qualified for safety-related use. It is
upstream `rustc` with added evidence, and its source is itself open source.
What costs money is the qualified binaries, the support and the
certificate. Its qualification covers particular versions and targets; at
the time of writing we could confirm it for the Cortex-M4 class of targets
but not for Armv8-M or RV32, which are two of our three.

The proofs of the core (ADR 0002) start from the compiler's intermediate
representation of the Rust code. Everything after that point is unproven:
optimisation, code generation, the linker.

## Decision

1. **Upstream `rustc`, pinned.** One version, in `rust-toolchain.toml`,
   changed only deliberately and followed by every check.
   `cargo xtask tools` fails when the installed tools differ from the pinned
   ones.
2. **Stable Rust only in what ships.** No nightly features, in any crate
   that is part of a device image. A nightly toolchain runs Miri and
   nothing else. This keeps the code buildable by Ferrocene, which follows
   stable Rust.
3. **The compiled core is tested against a reference model on every
   target.** The `selftest` scenario runs the enumeration of
   `dertos-model` on each of the three architectures (REQ-PORT-001). The
   same comparison runs for all values, on small task tables, in Kani,
   which like the proofs says nothing about machine code. A
   miscompilation of the core that shows in one of the cases that run
   would have to give the same wrong answer as an independently written
   model to go unnoticed; one that shows in no such case passes.
4. **Three architectures, one expected output.** Two different back ends
   (Arm and RISC-V) must produce the same behaviour.
5. **Overflow checks stay on** in release builds, and images must be
   **reproducible** (`cargo xtask reproducible`): what was tested is, byte
   for byte, what ships. Since 2026-12-08 `cargo xtask tools` fails when
   the overflow checks, the optimisation level or the other settings that
   `docs/verification/compiler.md` names are changed.

## Consequences

- No compiler certificate comes with DeRTOS. A product that needs one
  builds the same sources with a qualified toolchain and repeats
  `cargo xtask ci`; that is the adopter's step, and nothing in the code
  stands in its way.
- The standard library is not qualified either. The core uses almost none
  of it; `cargo xtask core-surface` lists what it uses and fails when the
  list grows. Ferrocene's qualified subset of `core` is the reference for
  what is acceptable there.
- Assembly and linker scripts are outside any compiler argument. They are
  covered by the scenarios and by seeded faults (`cargo xtask deep`).
- ADR 0006 is unchanged in substance: Ferrocene's source would be allowed
  by it; its paid binaries are not needed.
- ADR 0033 (2026-12-13) checks in every run of `ci` that the Arm
  programs build with the Rust of Ferrocene 26.08; Armv8-M is qualified
  only from 26.11.0 on, so that check has to follow (ADR 0033). A product
  may buy the qualification.
