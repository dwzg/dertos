# ADR 0033: Ready for a qualified compiler

Date: 2026-12-13. Status: accepted. Both checks are built; the Arm
programs use only certified functions of `core`, two exceptions aside.
Nothing is bought.

## TL;DR

DeRTOS needs no compiler certificate today, but a product built on it must be able to get one without a rewrite. For Rust that means Ferrocene: the upstream compiler with a qualification for safety standards, open source, whose qualified binaries and signed reports are sold. So the development tools stay free and open (ADR 0006), and a product may buy the qualification of an open-source tool when it is certified. To stay ready, `cargo xtask qualifiable` builds every program of the two Arm boards and the device with the Rust that the newest Ferrocene is made from (1.97.0), in every run of `ci`. `cargo xtask certified`, also in `ci`, compares every function of Rust's `core` library in those programs with the list of the part that the same Ferrocene release certifies, and fails on one outside it: the 23 that were outside are rewritten, and the compiler's division of 64-bit numbers is gone too. Ferrocene qualifies no 32-bit RISC-V target; the focus is on Cortex-M.

## ELI5

A product that keeps people safe must show that the tools that made it can be trusted. For the translator from our Rust to machine code, there is a company that has done that work and sells the papers. We do not buy them now, because nobody builds a product on DeRTOS yet. But we check every day that our code would go through their translator, so that whoever needs the papers can buy them and use our code as it is.

## Context

- ADR 0006 allows only open-source tools that cost nothing. ADR 0008
  builds with upstream `rustc` and leaves a certificate to the product,
  which "builds the same sources with a qualified toolchain". Nothing
  checked that this works.
- ADR 0031 qualifies the tools by the project itself. Its first two
  steps give evidence an assessor can weigh; they give no certificate.
  Its third step, which would have taken the compiler out of the
  argument, is paused (2026-12-13).
- The user, 2026-12-13: no certificate now, but be ready to get one;
  relying on free tools alone is too hard for a certified product.
- Ferrocene, as its public documents stated on 2026-12-13 (marked there
  as a preview of the development branch):
  - Release 26.08 is made from Rust 1.96 and 1.97 and is qualified by
    TÜV SÜD for ISO 26262 (ASIL D), IEC 61508 (SIL 3) and IEC 62304
    (class C).
  - Qualified targets include `thumbv7em-none-eabi` and
    `thumbv8m.main-none-eabi`, which are ours for the Cortex-M4 and the
    Cortex-M33 (the device too), in their baseline form, cross-compiled
    on x86-64 Linux only. No 32-bit RISC-V target is offered at all.
    Corrected 2026-12-15: that list is of the development branch, not of
    release 26.08. The release notes say that `thumbv8m.main-none-eabi`
    became qualified in 26.11.0, whose notes cover Rust 1.98 and 1.99;
    for `thumbv7em-none-eabi` the notes of 25.11.0 to 26.11.0 name no
    release. So the Rust that `cargo xtask qualifiable` builds with
    (1.97.0, that of 26.08) is not that of a release which qualifies the
    Cortex-M33; moving to the Rust of 26.11 is open.
  - A subset of `core` is certified for IEC 61508 SIL 2 and ISO 26262
    ASIL B. Code that uses more of `core` must justify it; the
    compiler's lint `ferrocene::unvalidated` names each such use.
  - Conditions of use include `panic = "abort"` (ours), static linking
    (ours), and that the user verifies `core::arch` and
    `core::hint::spin_loop`.
  - The source and the qualification documents are open source (MIT OR
    Apache-2.0). The binaries cost 25 euros a month per seat; signed
    qualification reports and assessor reports come with a contract
    whose price is agreed.

## Decision

1. **Tools for development and for the checks stay free and open
   source** (ADR 0006).
2. **A product may buy the qualification of an open-source tool** for
   its certification. For the compiler that is Ferrocene. A closed tool
   is still not used.
3. **`cargo xtask qualifiable`, in `ci`**: every program of
   `mps2-an505`, `mps2-an386` and the device is built with the Rust that
   the newest Ferrocene release is made from, `FERROCENE_RUST` in
   `xtask/src/main.rs`, listed in `docs/verification/tools.md` and
   checked by `cargo xtask tools`. A planted fault in `deep` uses a
   library function that came with Rust 1.98, and the check must fail.
   When Ferrocene releases a newer version, the number moves with it.
4. **The shipped code uses only what Ferrocene certifies of `core`.**
   `cargo xtask certified`, in `ci`, reads every function in LLVM's code
   of each Arm program but `selftest` and compares it with
   `xtask/ferrocene-core.txt`. That is the list of the release that
   `qualifiable` builds with, from the release branch of Ferrocene's open
   repository (`release/1.97`, file `ferrocene/doc/symbol-report.csv`),
   which `cargo xtask certified-list` writes anew from a copy of the
   file. The check fails if the list is that of another release, so the
   compiler and the list move together (the user, 2026-12-13: the
   released version and its list, not the development branch).
   Exceptions are named in the check with their
   reason: so far `spin_loop`. Of `compiler_builtins`, which the compiler
   calls by itself and no list of Ferrocene names, only the functions
   that copy, fill and compare memory may be in a program. Two planted
   faults in `deep` must make it fail.
5. **The work is for Cortex-M** (the user, 2026-12-13). **RISC-V stays
   outside** the qualification; its board stays in `ci` as the second
   code generator that ADR 0008 compares against. A product on RISC-V that needs a
   certificate has the evidence of ADR 0031 and an assessor's judgement,
   or waits for a qualified target.

## Consequences

- `ci` builds the Arm programs once more, about ten seconds a board
  when nothing changed.
- `ci/Containerfile` installs the Rust of Ferrocene too. The container
  is x86-64 Linux, the one kind of machine on which Ferrocene's builds
  are qualified.
- The list is taken from the release branch, not from a tag: the branch
  may have moved a little since the release was made. A product compares
  with the list of the release it buys, or runs the compiler's lint
  `ferrocene::unvalidated`.
- With the list of 1.97 instead of that of the development branch, one
  more function was outside: `core::hint::black_box`, in three test
  tasks of the scenario `isolation`, which do without it now.
- Open, for the day a product buys it: whether our settings (size
  optimisation, the program as one unit, overflow checks, no jump
  tables) are inside the qualification, which the public documents do
  not say; whether the qualification covers `memcpy`, `memset` and
  `memcmp` of `compiler_builtins`; the board's use of `spin_loop`,
  which the user of Ferrocene verifies.
- A tool of SIL 3 and a library of SIL 2: the compiler is a tool that may
  be used for software up to SIL 3; the certified part of `core` is
  software on the device with a capability of SIL 2. A safety function
  of SIL 3 needs more evidence for the functions of `core` it uses, or
  two independent channels. The product decides; its assessor judges.
- ADR 0006 and ADR 0008 refer to this record.
