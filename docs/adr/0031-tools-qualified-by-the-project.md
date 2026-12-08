# ADR 0031: The tools are qualified by the project itself

Date: 2026-12-08. Status: accepted as the plan. Step 1 is written
(`docs/verification/tool-qualification.md`); steps 2 and 3 are not built
yet. It adds to ADR 0008 and takes nothing back.

## TL;DR

DeRTOS will not rely on somebody else's certificate for its compiler, and will not leave the question to each product either. It qualifies its tools for its own use, in three steps. First the paperwork: every tool classified, a plan, a tool manual. Then validation: the compiler's own tests and tests of our own, run on our three targets with our settings. Last, as research and as the step that matters most: take the compiler out of the argument altogether, by checking the bytes of the image against the specification. That check does not know what language the bytes came from, so it is meant as a method for embedded software in C and C++ as well. No certificate comes of this; an assessor still has to accept the evidence.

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
- Written on 2026-12-08 as one document,
  `docs/verification/tool-qualification.md`: 9 tools of the first class,
  11 of the second, 10 gaps. The clauses are still from memory (its gap
  G1), and the gaps that are small pieces of work of their own (G5 to
  G10) are open.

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

### Step 3: the compiler leaves the argument altogether

Research, and the step that matters most. Steps 1 and 2 make a tool
more believable. This one makes belief unnecessary: **check the image,
not the tools that made it.**

What is checked is the bytes that are written to the device. What they
are checked against is a specification in Lean, with a model of the
processor that says what each instruction does. Lean checks the proof.
Then it does not matter what compiler, optimiser, linker or image tool
produced the bytes, or whether it has faults: a wrong image has no
proof.

Three things follow from starting at the bytes.

- **It is not about Rust.** Nothing in the check knows what language the
  bytes came from. The same method serves C, C++ and assembly, and C++
  is where it matters most, because nobody has a usable formal meaning
  of C++ source to check a compiler against. The work is therefore done
  as a method of its own, which DeRTOS is the first user of, and it is
  shown on C and C++ code from the start.
- **More than the compiler leaves.** For the core there is already a
  Lean model of the source, made by Charon and Aeneas, and proofs that
  it meets the specification. A proof that the image does what that
  model does makes the model a stepping stone: the translation to Lean
  is then no longer believed either, nor the linker, nor our own tools
  that write images.
- **Assembly is no special case.** The shell's trap entry and context
  switch are machine code like the rest. With a processor model that
  includes privilege, traps and memory protection, the isolation of
  tasks can be stated of the machine itself.

What stays believed: Lean's checker, the specification, the processor
model, and that the chip behaves as its model says.

In this order, each stage with a result that decides about the next:

1. **A survey that ends in a choice.** Which processor models for RISC-V
   and for the Arm M profile exist in a form Lean can use, and under
   what licence. What has been done before: a proven compiler exists
   for C, and one kernel written in C has had its machine code checked
   against its source; both are for C only. What a proof may rest on:
   only Lean's checker, as today, or also the answer of a solver, and
   what checking that answer costs.
2. **One small function, end to end**, from the real image for RISC-V,
   proven equal to its Lean model. And the same specification met by
   the machine code of a C and of a C++ version of that function from
   two other compilers: the claim that the method does not care about
   the language, shown where it is cheapest.
3. **Loops and memory**: a function over a table, with the layout of
   the data in memory taken from the compiler as a hint that the proof
   checks.
4. **A whole kernel entry** in a kernel image. A DeRTOS system is static:
   its tables have a fixed size and every loop a known bound, which is
   what makes checking a whole entry without a person plausible.
5. **The hash and the signature check**, which are long and need the
   proof built from parts.
6. **The shell on RISC-V**, with the privileged part of the processor
   model: no task reaches memory that is not its own, said of the
   machine.
7. **Arm.**

It has to run without a person in the end, because every build gives
new machine code. Each stage may fail or cost too much; a negative
result is written down as one, with what stopped it.

## What this does not give

- **A certificate.** The evidence is ours. An assessor of a product
  judges it, and has to be independent of us.
- **Absence of compiler faults**, from steps 1 and 2. Tests find faults
  that show in the tests. Only step 3 changes the kind of the argument,
  and only for the code that it reaches.
- **Anything about a real chip.** Validation in the emulator is
  validation against the emulator.
- **The shell, until stage 6 of step 3.** Its unsafe code and assembly
  stay tested, with the compiler trusted as far as step 2 carries.
- **A processor that differs from its model.** Step 3 moves the trust
  from the compiler to the model of the processor.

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
- The method of step 3 is kept apart from DeRTOS, so that it can be
  used for other embedded software. Where it lives is decided with its
  first stage.
