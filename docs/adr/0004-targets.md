# ADR 0004: Target architectures

Date: 2026-12-06. Status: accepted.

## TL;DR

Three processor families from the start: Cortex-M33 (the lead), Cortex-M4 and RISC-V RV32. A phase is finished only when all three pass the same tests with the same output.

## ELI5

We cook the same recipe in three different kitchens at once. If the dish only works in one of them, the recipe secretly depended on that kitchen, and we find out straight away.

## Decision

DeRTOS supports three architectures from the start, developed in parallel
with the first as the lead:

| Architecture | Rust target | QEMU machine |
|---|---|---|
| Arm Cortex-M33 (ARMv8-M Mainline), lead | `thumbv8m.main-none-eabi` | `mps2-an505` |
| Arm Cortex-M4 (ARMv7E-M) | `thumbv7em-none-eabi` | `mps2-an386` |
| RISC-V RV32IMAC | `riscv32imac-unknown-none-elf` | `virt` |

Within each phase a feature lands on the Cortex-M33 first; the phase is not
complete until the other two pass the same tests with the same trace.

## Why

Three ports keep the boundary between core and shell honest: anything that
leaks an architecture detail into the core shows up immediately. The
Cortex-M33 leads because it has the strongest security hardware (ARMv8-M
memory protection, stack limit registers, TrustZone).

## Consequences

- Soft-float targets first. Saving floating-point context is a separate,
  later step.
- Real hardware is chosen at the start of the energy phase. It must be usable
  with open-source debug tools (see ADR 0006).
