# ADR 0031: The tools are qualified by the project itself

Date: 2026-12-08. Status: accepted as the plan; nothing of it is built
yet. It adds to ADR 0008 and takes nothing back.

## TL;DR

DeRTOS will not rely on somebody else's certificate for its compiler, and will not leave the question to each product either. It qualifies its tools for its own use, in three steps. First the paperwork: every tool classified, a plan, a tool manual. Then validation: the compiler's own tests and tests of our own, run on our three targets with our settings. Last, and as research: take the compiler out of what must be trusted for the proven core, by checking the machine code itself. No certificate comes of this; an assessor still has to accept the evidence.

## ELI5

We have a cook we cannot prove perfect. So far we tasted the meal. Now we do three more things. We write down exactly which kitchen tools we use and what each could spoil. We make the cook pass a long cooking exam in our own kitchen, with our own pots. And one day we want a machine that checks every finished dish against the recipe, so that it no longer matters how good the cook is.

## Context

ADR 0008 chose an unqualified, pinned compiler and evidence about its
output. `docs/verification/compiler.md` says how far that evidence goes.
Two things in it led here:

- A known fault of the pinned compiler gives wrong code for all three
  targets, with other settings than ours. It sits in the part of the
  compiler that every target shares, so "three processors agree" does
  not find such a fault.
- The targets are ones that the compiler's own project builds but does
  not run its tests on.

IEC 61508-3 (clause 7.4.4) asks the user of a tool for a specification
of it, an assessment of how it can fail, and either evidence that it
does what its specification says or measures that catch what its faults
cause. A certified tool is one way to that evidence, not the only one.
The clause is about every tool whose output ends up in the product, not
only the compiler. IEC 62443-4-1 asks something else: that the tools are
the ones they are thought to be, from a controlled source, in a
protected environment.

These statements are from memory of the standards. The texts are not in
the repository; the first step checks them against the texts.

## Decision

The tools are qualified for this use: pinned versions, three targets,
the settings of the repository, and the part of Rust that the shipped
code uses. Three steps, each a piece of work with its own end.

### Step 1: classify, plan, write the manual

- Every tool gets a class by what its fault can do: put a fault into the
  image (compiler, linker, the tools that write images; and our own
  generator and the parts of `xtask` that write checksums, lists and
  signatures), fail to find one (Lean, Charon, Aeneas, Kani, Miri, QEMU,
  the checks of `xtask`), or neither.
- For each tool of the first class: what specifies it, how it can fail,
  what evidence there is, what catches its faults.
- A qualification plan, and a tool manual with the constraints of use:
  versions, settings, the language subset, what to repeat on a change.
- For IEC 62443-4-1: where each tool comes from, how what is installed
  is checked against what was published, and whether two unrelated
  machines build the same images.
- Done when the documents exist, every tool has a row, and each gap is
  named with the step that closes it.

### Step 2: validate the compiler where we use it

- The compiler's own test suite and the tests of the `core` library,
  run for our three targets with our settings, in the emulator.
- Tests of our own for each construct of the language that the shipped
  code uses, each traced to the paragraph of the Rust language
  specification (FLS) that it tests.
- A measurement that the tests take every branch of the machine code of
  the core in the images that ship, not only in the `selftest` image.
- The review of the compiler's known faults as a standing procedure
  (it exists: `compiler.md`).
- Done when the results are a report that names every test that fails
  and why that failure does or does not concern us, and the whole runs
  again by one command at a change of the compiler.

### Step 3: the compiler leaves the trusted base of the core

Research. The aim: for the proven core, nobody has to believe the
compiler, because the machine code that ships is itself checked against
what the proofs are about. In this order:

1. A survey that ends in a choice: which machine-readable models of
   RISC-V and of the Arm M profile can be used from Lean, what exists
   for checking a compiler's translation after the fact, and whether a
   second, unrelated code generator can build our targets by then.
2. The optimiser checked on our own code: for the core, every
   transformation that the compiler makes on its intermediate code is
   checked by a tool made for that, as far as such a tool reaches.
3. Machine code against the Lean model, RISC-V first: one function of
   the core, then the scheduler, then the rest. It has to run without a
   person, because every build gives new machine code.
4. The same for Arm.

Each of these may fail or turn out too costly. The survey and the first
function decide whether to go on; a negative result is written down as
one.

## What this does not give

- **A certificate.** The evidence is ours. An assessor of a product
  judges it, and has to be independent of us.
- **Absence of compiler faults**, from steps 1 and 2. Tests find faults
  that show in the tests. Only step 3 changes the kind of the argument,
  and only for the core.
- **Anything about a real chip.** Validation in the emulator is
  validation against the emulator.
- **The shell.** Its unsafe code and assembly stay tested, with the
  compiler trusted as far as step 2 carries.

## Consequences

- ADR 0008 stays: an upstream, pinned compiler; stable Rust; the
  comparison on the targets. A product can still build with a qualified
  compiler instead.
- The tools that we wrote ourselves and that write into images need the
  same answers as the compiler. So far they are tested and their output
  is checked by the first stage and the kernel on every start; step 1
  says whether that is enough.
- The checks get slower and larger with step 2. It runs at a change of
  the compiler, not on every change.
- Step 3 may add an axiom or a trusted tool that the audit of the proofs
  refuses today. That is decided when it comes up, in a record of its
  own.
