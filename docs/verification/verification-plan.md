# Verification plan

## TL;DR

Proof for the core, model checking for the shell's arithmetic, tests on the development machine and on three emulated processors, and a traceability check that ties all of it to the requirements and fails when any part changes without the others. One command, `cargo xtask ci`, runs everything; a second, `cargo xtask deep`, breaks things on purpose to show that the checks notice.

## ELI5

Different checks for different parts: mathematics for the thinking part, trying every case for the small calculations, and practice runs for the part that touches hardware. A checklist makes sure nothing was skipped, and now and then we plant a mistake on purpose to see that the checks catch it.

## Methods

| Method | Applies to | Tool | Run by |
|---|---|---|---|
| Proof | Kernel core (`dertos-core`) | Charon and Aeneas translate Rust to Lean 4; proofs in `proofs/` | `cargo xtask lean` |
| Model check | Pure functions of the shell, among them the encodings for the three memory protection units; the core against its reference model, for small tables | Kani | `cargo xtask kani` |
| Undefined-behaviour check | Host tests of all crates | Miri | `cargo xtask miri` |
| Test | Everything that builds on the development machine | `cargo test`, including random inputs and event sequences against the reference model | `cargo xtask test` |
| Test on target | The whole kernel with its shell; the compiled core against its reference model | The scenarios in `boards/qemu` (`schedule`, `faults`, `isolation`, `ipc`, `notify`, `irq`, `supervisor`, `sleep`, `budget`, `timeout`, `image`, `check`, `update`, `selftest`, and the tampered runs `forged`, `relisted` and `misplaced`), on QEMU machines for the three architectures; one expected output for all | `cargo xtask qemu` |
| Test on the device | The same, on a real Cortex-M33: the first stage, the kernel and the tasks in the flash of an STM32U575, with its memory protection unit, its clocks, its interrupt controller and its UART | Every scenario with the same expected output, the scenarios that need a device of the chip, a start on a record that was cut off (`cut`, ADR 0037), and a sleep without the probe (`alone`, ADR 0036); what the UART sends is heard through the probe's serial port and compared apart from what is printed (REQ-PORT-002, ADR 0032). Run by hand, with the board on the desk | `cargo xtask board` |
| Traceability | Requirements to code and evidence, hazards and threats to requirements | `cargo xtask trace` | same |
| Project checks | Dependencies, API documentation, image size, repeatable builds, tool versions, test coverage, what the core uses of the standard library, that tasks contain no unsafe code, that every seeded fault of `deep` still applies to the code | cargo-deny, rustdoc, cargo-llvm-cov and `xtask` itself | `cargo xtask deny`, `rustdoc`, `size`, `reproducible`, `tools`, `coverage`, `core-surface`, `tasks`, `seeds` |
| Stack bound | The kernel's stack in every kernel image: the deepest chain of calls from the two functions through which the kernel is entered, with what the trap entry and the processor add (ADR 0025). Fails if the bound is more than the memory that the layout leaves, or if it cannot be read | `xtask`, from the disassembly of `llvm-objdump` | `cargo xtask stack` |
| The constructs of the language | Every kind of syntax in the code that runs on a device: each has a test in `crates/dertos-constructs` that contains it, names its section of the language specification and passes, or a reason for none (`compiler.md`). The tests run in `selftest` on every board | `cargo xtask constructs`, `cargo xtask qemu` | same |
| A known fault of the compiler | Every program and library that is built for the RISC-V board: none may have a multiplication wider than 32 bits by a constant that the code generator moves out of its place, of which the pinned compiler makes wrong code (`compiler.md`). Fails first if the search does not find the multiplication in the case that shows the fault | `xtask`, from the code that `llc` prints | `cargo xtask hoisted` |
| Seeded faults | The checks themselves | Lean with a planted `sorry`, a planted axiom and a specification that calls the code it specifies; the scenarios with planted faults in assembly, timer and memory protection code and in the start-up code of tasks; the stack bound with a function that takes 4 KiB more and with a build that has jump tables; the injected faults with a kernel that does not compare its two copies, with one that does not check the images again and one that checks only the first again, and with a stack bound that is too small; cargo-mutants on the Rust code | `cargo xtask deep` |
| Injected faults | A running system on the emulated machines: single bits changed in the images before the start, and in the memory of the kernel while the processor waits (ADR 0023). Fails if a bit in the image of a task does not keep the system from starting, or if one in the memory of the kernel changes what the system does without halting it (ADR 0024), or if one in the image of a stopped task, changed while the system runs, does not halt a system that checks its images at an interval (ADR 0026), or if one in the image of the kernel, in the signed list or in its signature does not keep the system from starting (ADR 0029). Bits changed in the first stage itself are reported, not required: nothing checks it. The run without a changed bit also measures the stack that the kernel used, and fails if it is more than the bound (ADR 0025) | `xtask`, through the debug port of QEMU | `cargo xtask inject`, and with `cargo xtask deep` |

`cargo xtask ci` runs all of them except the last two, which take several
minutes more. Hosted CI runs both on every change (`ci/Containerfile`
describes the environment, with every tool at its pinned version). There
Kani checks two harnesses side by side instead of four (`KANI_JOBS=2`): the
largest one needs 5 GiB of memory, and a hosted runner has 16.

From 2026-12-08 to 2026-12-15 the hosted checks were switched off, while
the repository was private; they run again since it is public. In both
times `cargo xtask ci` runs on the development machine before every change
is pushed, and `cargo xtask deep` before a change of the core, the shell or
the checks is. The hosted run adds the second machine: a pass on another
processor and operating system, in a fresh environment. That had been lost
before 2026-12-08 already: a hosted run takes about eighty minutes, and a
newer change cancelled a run that had not finished, so the last run that
finished was that of commit `4ec56ea` and the runs of the 23 changes after
it were cancelled. Since 2026-12-15 a run that has started finishes
(`cancel-in-progress: false`); of the changes pushed meanwhile, the newest
waits for its turn.

On 2026-12-08 a second machine ran the checks again: `cargo xtask ci` of
commit `67b908c` passed on Linux on x86-64, in the container that
`ci/Containerfile` describes, built there from nothing. It is started by
hand for a commit, and is not yet run for every change.

`cargo xtask ci` is three stages: the checks that read the sources, the
build, and the checks of what was built with the tests and the proofs.
`cargo xtask deep` is a fourth. A stage begins when the one before it has
passed. With `DERTOS_JOBS` set to a number, that many checks of a stage
run at the same time, and so do the scenarios of a board, the campaigns of
injected faults and the seeded faults, each of these in a copy of the code:
what a machine with many processors is for. Without it one thing runs at
a time, as before. A check prints into a file of its own below
`target/stage`, which is shown when the check has ended, so the result
reads the same; only the order differs.

Many things at once can make the machine fail a tool: on the second
machine the container allowed 2048 processes and threads, the compiler
could not start its threads, and the tool that seeds faults into the Rust
code set fifteen faults aside as "does not build". So the slow checks
fail when what a tool printed shows such a failure (an error of the
operating system, a compiler that gave up): it is no fault found. The
copies that must pass as they are before a fault is seeded caught the
same failure for the other seeded faults.

## How a proof is connected to the code

1. `cargo xtask extract` runs Charon and Aeneas on `dertos-core` and writes
   Lean definitions to `proofs/DeRTOS/Extracted/`. The files are checked in.
2. `cargo xtask extract-check` regenerates them and fails if they differ, so
   the proofs are always about the current code.
3. `proofs/DeRTOS/Spec/` states what each function must do, in plain Lean.
   It uses the data types of the generated code and none of its functions:
   a specification that called the code would say that the code does what
   the code does.
4. `proofs/DeRTOS/Proofs/` proves that each generated function succeeds
   (no panic, no overflow, terminates) and returns what the specification
   says.
5. `proofs/DeRTOS/Audit.lean` is part of the build. It fails if any theorem
   depends on `sorry` or on an axiom outside the allowlist, and if a
   specification, or a definition that a theorem is stated with, uses a
   generated function.

What no tool checks is that a statement says what its requirement says.
`proof-audit.md` is the record of reading them against each other.

## What a reviewer needs to read

To accept a proven requirement, a reviewer reads the requirement, the
specification in `Spec/`, and the statement (not the proof) of the theorem
tagged `PROVES:` for it. Lean checks the rest. `cargo xtask trace` writes
`target/trace-report.md`, which puts each requirement next to those
statements.

## What keeps the parts from drifting apart

Each link between two parts is a check that fails when one side changes
without the other.

| Link | Check |
|---|---|
| Rust core to generated Lean | `extract-check` regenerates the Lean code and compares |
| Generated Lean to proofs | `lean` builds every proof; a proof module that the audit does not import fails the build |
| Proofs to honesty | The audit in the build: no `sorry`, no axiom beyond Lean's three, no specification that calls generated code |
| Core function to theorem | `trace`: every public function of the core has a theorem named after it |
| Requirement to evidence | `trace`: every requirement has an implementation and every kind of evidence it declares; every tag sits on an item of the right kind; no test is ignored |
| Requirement, theorem statement and specification to review | `trace`: `docs/requirements/trace.lock` records what was accepted. A changed requirement text, a changed or weakened theorem statement, a changed specification or a changed set of evidence fails until it is accepted again with `cargo xtask trace accept`, so the change shows in the commit |
| Hazards and threats to requirements | `trace`: each row names a known requirement, a check or the phase that will deal with it; each requirement answers a hazard or a threat |
| Core to independent model | `kani`, `test` and the `selftest` scenario compare them |
| Compiled code to tested code | `reproducible`; `tools` |
| Documents to rules | `documents` |

## Proof ladder

See ADR 0002. Status per requirement is the output of `cargo xtask trace`.
