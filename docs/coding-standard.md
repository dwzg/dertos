# Coding standard

## TL;DR

Choose the simplest design that works, make wrong states impossible to write down, and compute in pure functions so that hardware code only writes results. The core follows extra rules so that it can be translated to Lean; the shell is tested by breaking it on purpose.

## ELI5

These are the house rules for writing DeRTOS: keep everything small, tidy and unsurprising. Small things are easier to check, and here everything has to be checked.

## Principles

1. **Simplicity and elegance first.** Choose the smallest design that does
   the job. Less code is less to prove, review and certify. No speculative
   abstraction, no configuration nobody asked for, no placeholder code.
2. **Make invalid states unrepresentable.** Prefer a type that cannot hold a
   wrong value over a check that rejects one. Example: `mpu_v8::Access` has
   no writable-and-executable variant.
3. **Compute, then act.** Anything that can be computed goes in a pure
   function that can be proven or model-checked. Code that touches hardware
   only writes what was computed.
4. **Otherwise, ordinary good Rust.** `rustfmt` formatting, no clippy
   warnings, documented public items, tests next to the code, errors as
   values.

## All crates

- `#![no_std]`. No heap allocation in anything that runs on the device.
- No `unsafe` outside the crates that touch the machine: the architecture
  crates, `dertos-user` (a trap instruction and the start-up code of a
  task), `dertos-semihosting` (a trap instruction) and the boards. Each
  `unsafe` block carries a `// SAFETY:` comment stating why it is sound.
- A task, and every library that a task links, starts with
  `#![forbid(unsafe_code)]` and does not contain the word outside
  comments. `cargo xtask tasks` checks both. What cannot do without is
  added to the list in `xtask/src/tasks.rs`, by file and with the reason
  (ADR 0014).
- Checked or explicitly wrapping arithmetic outside the core
  (`clippy::arithmetic_side_effects` is on).
- No panicking calls (`unwrap`, `expect`, `panic!`) in code that runs on the
  device. The lints for them are on; tests are exempt.
- An exception to a lint states its reason in the attribute:
  `#[expect(lint, reason = "...")]` on an item, `#![allow(lint, reason =
  "...")]` for a whole crate. An exception without a reason does not pass.
- Requirement tags (`// IMPLEMENTS: REQ-...`, `// TESTS: REQ-...`,
  `// MODEL-CHECKS: REQ-...`) directly above the item they refer to. A
  `TESTS` tag belongs on a `#[test]` function, on a task of a scenario or on
  a check of `xtask`, a `MODEL-CHECKS` tag on a `#[kani::proof]` function. No test is ignored.
- A test must be able to fail. `cargo xtask deep` changes the code in small
  ways and expects a test to notice each; a change that survives means a
  missing test, or an entry in the list of changes that make no difference,
  with the reason.
- Code that only runs on a processor (register access) lives in a file of
  its own, apart from the arithmetic it uses, so that the arithmetic can be
  tested on the development machine.
- Every call in a kernel image goes to a function that is known when the
  image is built, and none comes back to where it began: no function
  pointer, no `dyn`, no `core::fmt`, no recursion, in the kernel, its
  architecture and its board. Otherwise the kernel's stack has no bound;
  `cargo xtask stack` reads the bound from the image and refuses an image
  without one (ADR 0025). Tasks are free of this rule.

## Documents

- Every document in `docs/` starts with two sections: `## TL;DR`, the point
  in a few sentences, and `## ELI5`, the same explained to someone with no
  background, by comparison with something familiar.
- `README.md` has neither. It stays short: what DeRTOS is, what is proven,
  a small roadmap, how to work with it. What each phase built is in
  `docs/progress.md`.
- A document is changed in the same change as what it describes, and its
  TL;DR and ELI5 with it.
- Write for a reader who arrives cold: full sentences, terms explained where
  they first appear, no references to conversations or to earlier versions.

## The shell

- The shell decides nothing. Whatever can be decided is decided by the core;
  whatever can be computed is a pure function with a Kani harness.
- A change to trap entry, trap exit or a context layout is tested by breaking
  it on purpose: a scenario must fail when a register is saved or restored
  wrongly, or when a task is resumed with the wrong privilege. The faults to
  seed are listed in `xtask/src/deep.rs`; a new mechanism in the shell adds
  one.
- A test on QEMU runs with instruction counting (`-icount`), never against
  real time, so that its trace is repeatable.
- A Kani harness states its conditions as distances, not as sums: `a + b`
  saturates or overflows at the end of the number range and the condition
  then means something else.

## The kernel core (`dertos-core`)

Everything in the core is translated to Lean by Aeneas and proven, so it is
written in the subset Aeneas handles well.

- `#![forbid(unsafe_code)]` and no dependencies, ever.
- No trait objects, no interior mutability (`Cell`, `RefCell`), no function
  pointers, no floating point.
- Functions take slices (`&[T]`, `&mut [T]`) rather than fixed-size arrays or
  const generics where possible: the proof then holds for every length.
  SHA-256 has arrays, of the lengths that the standard fixes.
- Loops are `while` loops over an index, with a single exit at the loop
  condition. No `return` or `break` out of a nested loop (Aeneas does not
  support it).
- Do not instantiate a generic type with a mutable reference (Aeneas does not
  support it).
- Copy an enum out of an indexed place before matching on a variant that
  carries data: write `let state = tasks[i].state;` and match on `state`.
  Matching on `tasks[i].state` directly fails in Aeneas with "Not allowed to
  expand enumerations with several variants".
- A function that writes to a slice does not also loop over it: Aeneas
  answers "Unimplemented". Put the loop in a function of its own (`fault`
  writes one state and calls `release`, which loops).
- Combine conditions that are more than a comparison with nested `if`s, not
  with `&&`: Aeneas translates `a && b` into two copies of what follows, and
  every copy has to be proven.
- Do not bind the result of a `match` that negates a `bool` together with
  the value matched on (`let owned = match region.owner { .. => !region.shared,
  .. }` followed by another use of `region`): Aeneas emits a pair whose
  second half Lean reads as a proposition, and the generated file does not
  compile. Put the `match` in a function of its own that returns the `bool`.
- Likewise, do not bind the `bool` that a `match` on the result of a call
  returns and then branch on it (`let own = match entry_of(..) { .. };
  if own { .. }`): the generated code binds a value that the proof tactics
  do not step through. Put the `match` in a function of its own (`owns`).
- Do not give a variable, parameter or field the name of a module of the
  crate (for example `task` when there is a module `task`): in the generated
  code it shadows the module and types from it no longer resolve. A task
  index is called `tid`.
- Do not name a variable after a Lean keyword (`until`, `end`, `from`, `to`,
  `at`, `show`, `have`, ...): it comes out quoted in the generated code. In
  the specifications and proofs the same holds, and there it does not
  parse.
- Plain arithmetic is allowed: the proofs show it cannot overflow.
- Every public function has a specification in `proofs/DeRTOS/Spec/` and a
  theorem in `proofs/DeRTOS/Proofs/` before it is merged.

## Lean

- No `sorry` and no new axioms on `main`. `DeRTOS/Audit.lean` enforces this.
- Specifications use the generated data types but never the generated
  functions. Proofs connect the two.
- For a loop over a table, make the loop invariant the specification itself
  applied to the part scanned so far. Prove how the specification extends by
  one element as pure lemmas about lists, separate from the generated code.
- One theorem per loop (`<function>_loop_spec`), then one per public function
  (`<function>_spec`, tagged `@[step]`).
- Every file in `proofs/DeRTOS/Proofs/` is imported by `DeRTOS/Audit.lean`.
- Do not use `name` as an identifier: it is a keyword once Aeneas is imported.
- `-- PROVES: REQ-...` on the theorem that discharges a requirement.
- No `bv_decide`: it proves with an axiom of its own, which the audit
  refuses. Prove a fact about bit vectors bit by bit
  (`BitVec.eq_of_getLsbD_eq`), or with `decide +kernel` if it has no
  variables.
- Do not let `simp` unfold a function that is applied many times over
  (`f^[48]`): it does not come back. State what is needed of it as a lemma
  and rewrite with that.
- A constant of the core is opaque to the proofs. State its value once,
  as a `@[simp]` lemma (`unfold lms.PATH; rfl`).
- A proof about bytes taken into a hash states what the hash has taken so
  far (`Hashes hash bytes`) and goes on from there with `step with`; it
  never opens SHA-256 again.
