# Machine code against a specification: the first experiment

Stage 2 of step 3 of ADR 0031. Not part of `cargo xtask ci`; nothing in a
shipped image depends on it.

## TL;DR

One function of the proven core, `checksum::with`, was compiled for RISC-V by five compilers from Rust, C and C++ sources. Lean proves about the bytes of four of the five results that they compute what the specification says, with no axiom but the three of Lean's logic, and about the Rust result also that it returns what the model returns that Aeneas made of the source. The statement is the same for every image and names no language and no compiler. The fifth image, in which GCC replaced the loop by a table, is not proven yet, and the small processor model that the proofs use is hand-written: tying it to the official RISC-V model is the next piece of work.

## ELI5

So far we checked the recipe and trusted the cook. Here we look at the finished dish instead: we take the actual machine instructions that came out of the compiler and prove, step by step, that they do the right thing. Then it no longer matters which cook made it, or from which recipe.

## What is proven

The function takes a checksum (CRC-32C) one byte further: a few lines of Rust
with a loop of eight rounds (`crates/dertos-core/src/checksum.rs`), and
the same in C (`c/checksum.c`) and in C++ with a template
(`cpp/checksum.cpp`). All were compiled for RV32IMAC with optimisation
for size, the Rust version with the settings of the repository.

| Image | Compiler | Machine code | Proven |
|---|---|---|---|
| Rust | `rustc` 1.100.0 | 38 bytes, 14 instructions, 9 of them compressed, a loop | yes; also against the Aeneas model |
| C | `clang` 23.1.7 | the same 38 bytes | yes (same bytes) |
| C++ | `clang++` 23.1.7 | the same 38 bytes | yes (same bytes) |
| C++ | `g++` 16.2.0 | 40 bytes, 14 instructions, other registers and order | yes |
| C | `gcc` 16.2.0 | 218 bytes, 74 instructions and a table of 1 KiB: the compiler saw a checksum and replaced the loop | not yet |

The statement, for each image (`checksum_with` in `lean/MC/Proof/`):

> If the bytes of the image are in memory at the address where they were
> linked, the program counter is at the first of them, `a0` holds a
> checksum and `a1` a byte (as an unsigned number, as the calling
> convention says), then after 63 steps the machine is at the address in
> `ra`, `a0` holds `sumWith sum byte` of the specification
> (`proofs/DeRTOS/Spec/Checksum.lean`), the memory is as it was, and so
> is every register that a function has to keep.

For the Rust image there is also `Rust.agrees_with_model`: the function
`checksum.with` that Aeneas generated from the Rust source returns a
value, and the bytes leave that value in `a0`. This is the chain of
ADR 0031 for one function: bytes, model, specification.

Lean reports for all of them: `depends on axioms: [propext,
Classical.choice, Quot.sound]`. Checking everything takes under a minute.

## How

- `lean/MC/Rv32.lean`: a machine with a program counter, 32 registers and
  memory; seven kinds of instruction; a decoder for their 32-bit and
  their compressed forms; `run`. About 300 lines.
- `tools/image.py` turns a linked program into Lean data: its bytes, and
  for every instruction a lemma "these bytes decode to this instruction"
  and a lemma "so one step of the machine does this". Lean decodes; the
  script only writes down what Lean printed, and Lean checks every lemma.
- A proof runs the code symbolically, instruction by instruction, in
  blocks: before the loop, one round of the loop, after the loop. An
  induction over the count joins the rounds. The one fact about bits (the
  compiled round has no branch, the specification has one) is proven by
  `grind`.
- `tools/compare.py` compares the decoder with a disassembler: all 102
  instructions of the three different machine codes agree.

## What it does not show

- **The machine is hand-written.** It is believable only as far as it was
  read and compared with a disassembler. The official RISC-V model
  (Sail) was generated for 32 bits and builds in Lean (see ADR 0031);
  lemmas that tie each instruction form of this machine to that model
  are the next step.
- **The Rust function is not taken from a kernel image.** There the
  compiler inlines it. Here a crate of four lines keeps it as a function
  of its own, compiled with the same settings.
- **The fifth image.** Its 74 instructions are too many for the tactic
  as it is. The state is kept as one expression that grows with every
  instruction: 13 instructions take nine seconds, about half of that in
  Lean's kernel, and 24 did not finish in four minutes. The next
  version is to keep what is known about the state as separate facts.
  The facts about turning a word around are also beyond `grind` in one
  piece.
- No memory is written, nothing traps, no interrupt arrives: the
  function does none of that. The machine has no privilege levels.

## Found on the way

- The calling convention is part of the statement: both compilers rely
  on `a1` holding the byte with its upper bits zero.
- A proof can be right and still be refused by Lean's kernel for
  running too deep: a simplification that used a fact "by definition"
  next to arithmetic on 32-bit constants left the kernel to add a large
  constant one by one. The tactic `instr` works in passes that keep the
  two apart.
- `bv_decide` would prove the fact about bits at once, and adds an axiom
  of its own for it (`…._native.bv_decide.ax_…`), which the audit of the
  repository refuses. `grind` proved it within the three axioms.

## Repeating it

```sh
(cd ../../proofs && lake build)   # the specification and the model
./check.sh                        # checks every proof here, under a minute
./build.sh                        # compiles and links again, writes the Lean data again
```

`check.sh` needs only Lean. `build.sh` also needs `riscv64-elf-gcc` and
a `clang` with the RISC-V back end (on macOS: `brew install
riscv64-elf-gcc llvm`). Other versions of the C compilers will give
other bytes; then the generated files under `lean/MC/Image/` change, and
whether the proofs still pass is the interesting question.
