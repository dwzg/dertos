# Machine code against a specification: the first experiment

Stage 2 of step 3 of ADR 0031. Not part of `cargo xtask ci`; nothing in a
shipped image depends on it.

## TL;DR

One function of the proven core, `checksum::with`, was compiled for RISC-V by five compilers from Rust, C and C++ sources. Three different machine codes came out, one of them with a table in place of the loop. Lean proves about the bytes of all five results that they compute what the specification says, with no axiom but the three of Lean's logic and without a solver, and about the Rust result also that it returns what the model returns that Aeneas made of the source. The statement names no language and no compiler. The small processor model that the proofs use is hand-written; tying it to the official RISC-V model has begun, with the registers and thirteen of its seventeen forms of instruction, and is the next piece of work.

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
| C | `gcc` 16.2.0 | 218 bytes, 74 instructions and a table of 1 KiB: the compiler saw a checksum and replaced the loop | yes |

The statement, for each image (`checksum_with` in `lean/MC/Proof/`):

> If the bytes of the image are in memory at the address where they were
> linked, the program counter is at the first of them, `a0` holds a
> checksum and `a1` a byte (as an unsigned number, as the calling
> convention says), then after 63 steps (74 for the table version) the
> machine is at the address in `ra`, `a0` holds `sumWith sum byte` of
> the specification (`proofs/DeRTOS/Spec/Checksum.lean`), the memory is
> as it was, and so is every register that a function has to keep.

For the table version "the bytes of the image" are the code and the
table; nothing is assumed about what the table contains.

For the Rust image there is also `Rust.agrees_with_model`: the function
`checksum.with` that Aeneas generated from the Rust source returns a
value, and the bytes leave that value in `a0`. This is the chain of
ADR 0031 for one function: bytes, model, specification.

Lean reports for all of them: `depends on axioms: [propext,
Classical.choice, Quot.sound]`. Checking everything takes about a minute.

## How

- `lean/MC/Machine.lean`: a machine with a program counter, 32 registers
  and memory; eleven kinds of instruction; a decoder for their 32-bit
  and their compressed forms; `run`. About 250 lines that import
  nothing, so that the official model's version of Lean reads them too.
- `lean/MC/Rv32.lean`: what holds of a state after a write, and the
  tactics that take an image through its instructions.
- `tools/image.py` turns a linked program into Lean data: its bytes, and
  for every instruction a lemma "these bytes decode to this instruction"
  and a lemma "so one step of the machine does this". Lean decodes; the
  script only writes down what Lean printed, and Lean checks every lemma.
- A proof runs the code symbolically, one instruction at a time (the
  tactic `instr`), in blocks: before the loop, one round of the loop,
  after the loop. An induction over the count joins the rounds. Every
  value that an instruction writes gets a name, so the state stays a
  short list of names however large the expressions become; 41
  instructions in a row take a few seconds.
- What is left after the code has run is mathematics. For the loops it
  is one fact about bits (the compiled round has no branch, the
  specification has one), which `grind` proves. For the table version
  it is more: the code turns the word around bit by bit, takes eight
  steps at once from the other end with a word of the table, and turns
  the result back. That turning around reverses the bits is shown bit
  by bit, 32 cases; that the 256 words of the table are what eight
  steps give is computed by Lean's kernel.
- `tools/compare.py` compares the decoder with a disassembler: all 102
  instructions of the three different machine codes agree.

## What it does not show

- **The machine is hand-written**, and only begun to be tied to the
  official RISC-V model (Sail, generated for 32 bits, see ADR 0031).
  What exists is outside this repository, because the model's support
  library for Lean has no licence yet. There Lean proves two things.
  The model's own functions for reading and writing a register do to
  its state what `get` and `set` do to the machine's, for all 32 by 32
  pairs of registers. And for fifteen of the machine's twenty-four
  forms of instruction (`add`, `sub`, `sltu`, `xor`, `or`, `and`;
  `addi`, `sltiu`, `xori`, `ori`, `andi`; `lui`; `slli`, `srli`,
  `srai`) the model's code leaves the registers as the machine's
  `exec` does and the memory alone. The lemmas about the registers, the instructions with
  a constant and `lui` rest on the three axioms. The other two also
  list some of the model's own 75 (nine for the instructions on two
  registers, five for the shifts) although no instruction of theirs
  uses one: the model defines a group of instructions in one function,
  and those groups also contain floating-point and atomic instructions,
  parts of which the model leaves to the platform. Not tied yet: the
  loads and stores, the branches and the jumps, which need the model's
  program counter, its memory and its settings (which extensions are
  on, the privilege level); fetching and decoding, the compressed forms
  among them; and the model's step with traps and interrupts.
  Until then the machine is believable as far as it was read and
  compared with a disassembler.
- **The Rust function is not taken from a kernel image.** There the
  compiler inlines it. Here a crate of four lines keeps it as a function
  of its own, compiled with the same settings. In the kernel image of
  the system `check` for RISC-V it is inlined once, into
  `images_intact`: 248 bytes, 93 instructions, four loops inside one
  another, bytes read from the images and a small array kept on the
  stack. For that the machine got stores, loads of a byte, unsigned
  comparisons and `jal` (seven of its twenty-four forms; the five
  proofs above use the other seventeen). Lean decodes all 93
  instructions (`lean/MC/Image/Kernel.lean`) and the disassembler
  reads each of them the same way. Nothing is proven about them yet.
- **It is not automatic.** Where a block of code ends, and what holds
  there, was written by hand for each machine code, and so were the
  lemmas about the table version. Every build gives new machine code, so
  this is the part that has to go.
- No memory is written, nothing traps, no interrupt arrives: the
  function does none of that. The machine can write memory since the
  kernel's function was read, but no proof here has had to follow a
  write. The machine has no privilege levels.

## Found on the way

- The calling convention is part of the statement: both compilers rely
  on `a1` holding the byte with its upper bits zero.
- Lean's kernel can be made to compute where it should only compare,
  and then a proof that is right takes for ever to check. The first
  version of the tactic took a step "by definition"; the kernel then
  unfolded the function that runs the machine at the number of steps
  that remained, and the time doubled with every instruction: 4 seconds
  for 13 instructions, 9 for 14, 23 for 15. Taking the step by
  rewriting with a lemma removed it. Earlier, the same kind of step
  next to arithmetic on 32-bit constants made the kernel add a large
  constant one by one.
- A rule that only reorders (here: the registers of the state in
  ascending order) makes Lean's simplifier compare whole expressions,
  and it does that without regard to parts that occur twice. With
  values that double at every stage of the bit reversal this stopped
  the tactic at the 17th instruction; naming the values removed it.
- No fact needed a solver. `bv_decide` would prove the facts about bits
  at once, and adds an axiom of its own for each (`…._native.bv_decide
  .ax_…`), which the audit of the repository refuses. `grind` and a
  case for each bit did it within the three axioms: 0 of the 5 images
  needed the exception that ADR 0031 leaves open.
- GCC's table version needs sixteen lemmas that its loop version does
  not, all about the method the compiler chose (bit reversal, a table),
  none about the function. Whoever proves machine code proves the
  compiler's ideas with it.

## Repeating it

```sh
(cd ../../proofs && lake build)   # the specification and the model
./check.sh                        # checks every proof here, about a minute
./build.sh                        # compiles and links again, writes the Lean data again
```

`build.sh` also reads `images_intact` from the kernel of the system
`check`, if `cargo xtask qemu riscv32-virt` has built it.

`check.sh` needs only Lean, as `proofs/` has it. `build.sh` also needs `riscv64-elf-gcc` and
a `clang` with the RISC-V back end (on macOS: `brew install
riscv64-elf-gcc llvm`). Other versions of the C compilers will give
other bytes; then the generated files under `lean/MC/Image/` change, and
whether the proofs still pass is the interesting question.
