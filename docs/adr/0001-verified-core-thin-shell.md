# ADR 0001: Verified core, thin shell

Date: 2026-12-06. Status: accepted.

## TL;DR

The kernel is split into a core that only decides (safe Rust, proven in Lean) and a shell that only does (unsafe code and assembly, tested). The core never calls the shell.

## ELI5

Picture a chess player who never touches the board and a helper who moves the pieces. The player only thinks, so every thought can be checked with mathematics. The helper only moves what he is told, so there is very little he can get wrong.

## Context

DeRTOS is to be formally verified from the first line of kernel code, using
Lean 4. Aeneas translates Rust to Lean, but only safe Rust. A kernel cannot
avoid unsafe code: it switches contexts, writes hardware registers and copies
memory between tasks.

## Decision

The kernel is split in two.

- The **core** (`dertos-core`) is the kernel as a pure state machine in safe
  Rust with no dependencies. The shell hands it an event; it returns a
  decision. All kernel logic lives here. It is translated to Lean by Aeneas
  and proven.
- The **shell** (`dertos-arch-*`, later `dertos-kernel`) executes the core's
  decisions on hardware. It contains all unsafe code and assembly. It is
  model-checked with Kani, run under Miri, and tested on QEMU.

The core never calls the shell. Control flows shell → core → shell.

## Consequences

- The core needs no traits, callbacks or architecture generics, so it stays
  inside the Rust subset Aeneas supports, and one set of proofs covers all
  architectures.
- The shell is trusted, not proven. It must stay small, and anything that can
  be computed rather than done (register values, address checks) belongs in
  pure functions that can be proven or model-checked.
- A decision the core returns must be complete enough for the shell to
  execute without making choices of its own.
