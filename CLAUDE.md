# DeRTOS

A formally verified Rust RTOS for industrial sensors. Read `README.md` for
the overview and `docs/adr/` for the decisions behind it.

## Rules

- **Simplicity and elegance are a primary goal.** Smallest design that does
  the job; no speculative abstraction or placeholder code. Otherwise follow
  ordinary Rust and software-engineering practice. Details:
  `docs/coding-standard.md`.
- **Open-source and free tools and dependencies only** (ADR 0006).
- **`dertos-core` is proven.** It is safe Rust with no dependencies, written
  in the subset Aeneas supports. A change to it is not done until the Lean
  code is regenerated and the proofs pass.
- **No `sorry`, no new axioms.** The Lean build fails on either.
- **Tasks contain no unsafe code.** A task and every library it links
  forbid it; `cargo xtask tasks` checks. An exception is a line in
  `xtask/src/tasks.rs` with its reason (ADR 0014).
- **Every requirement is traced.** New behaviour needs a requirement in
  `docs/requirements/` and `IMPLEMENTS:` / `PROVES:` / `MODEL-CHECKS:` /
  `TESTS:` tags.
- **Safety and security documents move with the code.** Update
  `docs/safety/hazard-analysis.md` and `docs/security/threat-model.md` in
  the same change as a feature that affects them.
- **Every document in `docs/` has a TL;DR and an ELI5.** It starts with a
  `## TL;DR` section (the point in a few sentences) and a `## ELI5` section
  (the same for someone with no background). Keep both true when the
  document changes. `cargo xtask documents` checks that they exist.
- **`README.md` stays short.** What DeRTOS is, what is proven, a small
  roadmap, how to work with it; no TL;DR, no ELI5, no account of what was
  built when. That account is `docs/progress.md`: update it in the same
  change as a step of a phase, and the roadmap's state when it changes.
- **Accepting is reviewing.** `cargo xtask trace accept` records that a
  changed requirement, theorem statement or specification was reviewed.
  Read `target/trace-report.md` first, and say in the commit message what
  changed in meaning.
- Commit and push at every logical checkpoint, once `cargo xtask ci` passes.

## Commands

```sh
cargo xtask ci        # everything; must pass before a change is done
cargo xtask <check>   # one check; `cargo xtask` lists them
cargo xtask deep      # seeded and injected faults; slow; run when the shell or the checks change
                      # DERTOS_JOBS=n lets ci, deep and inject do n things at once: the checks of a stage,
                      # the scenarios of a board, the seeded faults (a copy of the code each)
cargo xtask inject [board]   # single bits changed in running systems (ADR 0023); part of deep
cargo xtask qemu <board>   # mps2-an505 (M33), mps2-an386 (M4), riscv32-virt
cargo xtask board [scenario]   # on the NUCLEO-U575ZI-Q on the desk, with probe-rs (ADR 0032); not part of ci
cargo xtask extract   # regenerate proofs/DeRTOS/Extracted after changing dertos-core
cargo xtask key <file>   # a new private key that signs systems (ADR 0029); never commit one
```

If `cargo` is not on the PATH, it is at `~/.cargo/bin/cargo`.

## Changing the core

1. Edit `crates/dertos-core`, with unit tests.
2. `cargo xtask extract`.
3. Write or update the specification in `proofs/DeRTOS/Spec/` and the proof
   in `proofs/DeRTOS/Proofs/`.
4. `cargo xtask ci`.

Never edit `proofs/DeRTOS/Extracted/` by hand.

## Lean proofs

Aeneas's own guides are the reference: `documentation/proof-strategies.md`
and `documentation/tactics-reference.md` in the Aeneas checkout
(`~/.local/share/dertos-tools/aeneas`). Tool versions and installation:
`docs/verification/tools.md`.
