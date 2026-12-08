# Machine code against a specification: the first experiments

Stages 2 and 3 of step 3 of ADR 0031. Not part of `cargo xtask ci`;
nothing in a shipped image depends on it.

## TL;DR

One function of the proven core, `checksum::with`, was compiled for RISC-V by five compilers from Rust, C and C++ sources. Three different machine codes came out, one of them with a table in place of the loop. Lean proves about the bytes of all five results that they compute what the specification says, with no axiom but the three of Lean's logic and without a solver, and about the Rust result also that it returns what the model returns that Aeneas made of the source. The statement names no language and no compiler. The same is then done for a function as it stands in a real kernel image, `images_intact` with the checksum inlined: 93 instructions, four loops inside one another, a frame on the stack, bytes read from the images. Lean proves that these bytes answer yes exactly if every code region of the table they are given holds an intact image. A third subject is a function of the proven core that stands on its own in that image, `kernel::set`, which reads and writes the table of tasks: Lean proves that its bytes do to the table in memory what the model that Aeneas made of the source does to its table. How a task lies in memory is the compiler's choice; the proof takes it as a hint and checks it. The small processor model that the proofs use is hand-written; tying it to the official RISC-V model has begun, with the registers and fifteen of its twenty-four forms of instruction. A stretch of code without a loop needs no statement of its own any more; what holds each time round a loop, and the statement at the end, are still written by hand.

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
Classical.choice, Quot.sound]`.

### A function of a real kernel image

In a kernel the compiler does not keep `checksum::with` as a function. In
the kernel image of the system `check` for RISC-V
(`target/riscv32imac-unknown-none-elf/release/check`) it is inlined once,
into `images_intact`, which the kernel calls before the first task runs
and again at every check (ADR 0022, ADR 0026). That function is 248
bytes, 93 instructions: a loop over the regions of the system; for a
region of code two loops that read the two words of its trailer, a byte
at a time, through an array of four numbers on the stack; a loop over the
bytes of the image; and inside it the loop of eight division steps.

The statement (`images_intact` in `lean/MC/Proof/Kernel.lean`):

> If the 248 bytes are in memory where they were linked, the program
> counter is at the first of them, `a0` holds the address of a table of
> `count` regions of 20 bytes each and `a1` holds `count`, and the 32
> bytes below the stack pointer hold none of the code, of the table, or
> of a region that the table calls code, then after some number of steps
> the machine is at the address in `ra`. `a0` holds 1 if every region of
> the table is no code or holds an intact image, and 0 if one does not.
> No memory outside those 32 bytes has changed, and no register that a
> function has to keep.

A region holds an intact image (`Intact`, in the same file, after
`intact` in `crates/dertos-kernel/src/lib.rs`) if it has room for the
two words of a trailer, the first of them, the length, is at least one
and at most the room before the trailer, and the second is `checksum` of
that many bytes from the start of the region, where `checksum` is the
specification of the proven core (`proofs/DeRTOS/Spec/Checksum.lean`).

Lean reports the same three axioms. Checking everything takes under two
minutes, this proof half a minute of it.

### A function of the proven core, with its data in memory

`images_intact` is shell code, with no model to prove against. In the
same image one function of the proven core stands on its own:
`dertos_core::kernel::set`, which sets notifications for a task (94
bytes, 36 instructions, no loop). It gets the address of the table of
tasks, the number of a task, the bits, and the address of room for its
result. For this function there is the model that Aeneas made of the
source, and its proof against the specification (`set_spec` in
`proofs/DeRTOS/Proofs/Kernel.lean`).

The statement (`set_agrees` in `lean/MC/Proof/KernelSet.lean`):

> The model returns a table and an effect, for a table of two tasks and
> a task of it. If the 94 bytes are in memory where they were linked,
> the program counter is at the first of them, that table lies at the
> address in `a1`, `a2` holds the number of the task and `a3` the bits,
> `a0` holds the address of twelve bytes for the effect, and code, table
> and those twelve bytes lie apart, then after some number of steps the
> machine is at the address in `ra`; the model's table lies where the
> table was and the model's effect where the twelve bytes are; no other
> memory has changed, and no register that a function has to keep.

"Lies at" is a definition of the proof (`TaskAt`, `TableAt`, `EffectAt`):
a task is 80 bytes; the number of its state is eight bytes at 24, 0 or 1
for a task that waits for a message (without or with a time limit), 2 for
runnable, 3 for sleeping, 4 for faulted, 6 and 7 for the two states of
sending; its kept notifications are the word at 72. An effect is a number
(0 for nothing, 2 for a notification) and, for a notification, the task
and the bits in the next two words. All of this is the compiler's choice
for this build. None of it is assumed: with a wrong offset or a wrong
number the proof does not pass. A first guess of 5 for a state did not;
the compiler leaves a gap there.

Three axioms, six seconds, about 310 lines.

## How

- `lean/MC/Machine.lean`: a machine with a program counter, 32 registers
  and memory; twelve kinds of instruction; a decoder for their 32-bit
  and their compressed forms; `run`. About 250 lines that import
  nothing, so that the official model's version of Lean reads them too.
- `lean/MC/Rv32.lean`: what holds of a state after a write to a register
  or to memory, and the tactics that take an image through its
  instructions.
- `tools/image.py` turns a linked program into Lean data: its bytes, and
  for every instruction a lemma "these bytes decode to this instruction"
  and a lemma "so one step of the machine does this". Lean decodes; the
  script only writes down what Lean printed, and Lean checks every lemma.
- A proof runs the code symbolically, one instruction at a time. The
  tactic `walk` finds the lemma for each instruction by where the
  program counter is, so a proof names no instruction; it goes on to the
  end of the run, to an address that it is told (`walk_to`), or to a
  branch that the facts at hand do not decide. Every value that an
  instruction writes gets a name, so the state stays a short list of
  names however large the expressions become; 41 instructions in a row
  take a few seconds.
- A loop is an induction over its count. The proofs of the five small
  images state the pieces with their numbers of steps: before the loop,
  one round, after the loop. The proof of the kernel's function counts
  nothing: it says that a state leads to one of which something holds
  (`Leads`), and a loop is stated with the state that it leaves, written
  out: the state it began with, these registers set to these values, and
  a register whose value nobody needs set to some value. The walk then
  goes on from that state, and nothing has to be said about what the
  loop left alone.
- What is left after the code has run is mathematics. For the loops it
  is one fact about bits (the compiled round has no branch, the
  specification has one), which `grind` proves. For the table version
  it is more: the code turns the word around bit by bit, takes eight
  steps at once from the other end with a word of the table, and turns
  the result back. That turning around reverses the bits is shown bit
  by bit, 32 cases; that the 256 words of the table are what eight
  steps give is computed by Lean's kernel.
- The kernel's function writes memory, so the tactic also keeps the
  stores in the state, below the registers. A
  load is looked up in the stores before it. Whether two places on the
  stack are the same is a question about two constants, because an
  address on the stack stays "stack pointer plus a constant"; that a
  place in an image is none of the frame is an assumption of the
  statement. A branch that the facts at hand decide is decided; one
  that they do not is split, and both sides are walked. The code for one
  region is one such walk, from its first instruction through the two
  words of the trailer and the loop over the bytes to one of four ends,
  with no statement for any stretch on the way. Three inductions make
  the loops over bits, bytes and regions. Written by hand are: what
  those loops leave; what holds from one region to the next (the
  constants that the entry put into registers, and which registers and
  which 20 bytes of the frame the code for a region may change); what
  the code's last comparison has to do with an intact image; and the
  theorem.
- The function of the core has its data in memory, in two places: the
  table of tasks and the room for its result. That two areas lie apart
  (`Apart`) is two inequalities, so that arithmetic decides whether a
  load sees a store before it. The proof goes in three layers: the
  three ways through the code, each said of the number it finds at the
  state of the task; one task in any state, against what the
  specification does to that task; and the table of two tasks, where
  the task that is not meant is shown to be as it was.
- `tools/compare.py` compares the decoder with a disassembler: all 231
  instructions of the five different machine codes agree.

## What it does not show

- **The machine is hand-written**, and only begun to be tied to the
  official RISC-V model (Sail, generated for 32 bits, see ADR 0031).
  What exists is outside this repository, because the model's support
  library for Lean has no licence yet. There Lean proves two things.
  The model's own functions for reading and writing a register do to
  its state what `get` and `set` do to the machine's, for all 32 by 32
  pairs of registers. And for fifteen of the machine's twenty-five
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
- **One function of one image.** The kernel's function is proven for the
  kernel of one system (`check`) and one architecture. Another system
  gives other bytes; the proof was not tried on them.
- **What the statement of the kernel's function leaves out.** It speaks
  of memory, not of Rust: that a region is 20 bytes with its base at 8,
  its size at 12 and a byte at 17 that is 2 for code was read off the
  machine code, not checked against the compiler's layout of `Region`.
  `Intact` was written for this proof after the Rust source of
  `intact`, which is shell code without a Lean model; only the checksum
  in it is the specification of the proven core. That the frame holds
  none of the code, the table or an image is assumed; in a system it
  follows from where the generator puts the kernel's stack, which is
  not part of the statement. How many steps the function takes is not
  bounded. And the board's `read` is an ordinary load in this image;
  the machine has no memory protection, so a load never traps.
- **`set` is proven for what it touches, and for this system.** The
  definition of how a task lies in memory names the state and the kept
  notifications, the two things that `set` reads or writes; the other
  fields of a task are not described yet. The numbers 3, 6 and 7 for
  three of the states, and 0 against 1, are checked only as far as
  `set` tells states apart. The code is compiled for a table of two tasks (the
  bound is a constant in it), and the theorem is about two. The model
  fails for a task that is not in the table, and there the code calls
  the function that stops the kernel; that way through the code is not
  walked, because the theorem is about a task of the table. And the
  effect has other forms than the two that `set` returns, which
  `EffectAt` does not describe.
- **It is not automatic.** Where a loop is, and what holds each time
  round it, was written by hand for each machine code, and so were the
  lemmas about the table version. For the kernel's function the proof is
  about 640 lines. Its first version, which stated each of 19 blocks
  without a loop inside, had about 1000; those statements are gone. The
  statements of the loops are left, and they name addresses and
  registers of this build. Every build gives new machine code, so this
  is the part that has to go next: a tool can find the loops, and has
  to be told, or take from the proofs of the source, what holds each
  time round.
- Nothing traps and no interrupt arrives: the functions do none of
  that. The machine has no privilege levels.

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
- To say what a piece of code leaves alone ("every register but
  these") is the habit from proofs about programs, and it costs a proof
  at every place where two pieces join. To say which state the piece
  leaves, written out, costs none: the next piece starts from it. The
  kernel's proof lost a third of its lines to this, and the pieces
  without a loop lost their statements altogether.
- A register that cannot be written must not be written in the model
  either. The machine recorded a write to `x0` and hid it at every
  read. No instruction could tell the difference, but two states that
  no instruction can tell apart were then not the same state, and a
  proof that says which state a loop leaves failed at a plain jump
  (`jal x0`). A write to `x0` now leaves the state as it is. The lemmas
  that tie the machine to the official model state the same as before
  and pass again.
- The rule that puts the registers of a state in ascending order is one
  that the simplifier applies only if it finds the result smaller in an
  order of its own, and that order looks at the values too. So some
  states stayed out of order, and two descriptions of one state did not
  match. A small procedure that compares the register numbers and
  nothing else took the rule's place.
- How the compiler numbers the states of a task is nowhere written
  down for a reader of the source. `Receiving` carries an optional time,
  and the compiler puts the other states into numbers that this option
  does not use: 2, 3, 4, then a gap at 5 where `Receiving` would come
  in the order of the source, then 6 and 7. The code relies on it: it
  subtracts 2 and takes 3, the gap, for "waits for a message". With 5,
  the plausible next number, for a task that has sent a message, the
  proof does not pass: the code would take that task for one that waits
  for a message. This is what "the layout is a hint that the proof
  checks" means in practice. The size of a task and the two offsets
  were also asked of the compiler (`offset_of!`, in a probe outside
  this repository), which agrees.
- The compiler built `set` for this system: the bound of the table, 2,
  is a constant in the code, and the length that the source passes is
  not there. A proof about the bytes is a proof about one system.
- A lemma about areas that lie apart was false as first written: an
  empty part at the very end of an area does not lie apart from what
  follows the area. Linear arithmetic gave the counterexample. And the
  rule of Lean's library that computes a shift of a constant has two
  names, one for the function and one for the notation; with the wrong
  one a shift by a constant stayed in every address.
- No fact needed a solver. `bv_decide` would prove the facts about bits
  at once, and adds an axiom of its own for each (`…._native.bv_decide
  .ax_…`), which the audit of the repository refuses. `grind` and a
  case for each bit did it within the three axioms: 0 of the 5 images
  needed the exception that ADR 0031 leaves open.
- GCC's table version needs sixteen lemmas that its loop version does
  not, all about the method the compiler chose (bit reversal, a table),
  none about the function. Whoever proves machine code proves the
  compiler's ideas with it.
- The same in the kernel's function, in small. `checksum::with` inverts
  its argument and its result; inlined into the loop over the bytes,
  the two inversions between one byte and the next are gone, and one is
  left before the loop and one after. `0 < length && length <= room`
  became one comparison, `length - 1 < room`. And a word of the trailer
  is read through an array of the numbers 0 to 3 that the code first
  writes to the stack. Each needs a lemma or an invariant of its own.
- Lean computed where it should compare in six more places, and each
  time the sign was a proof that did not come back, not an error. To
  close a goal with a fact that was the same only after unfolding how
  the machine runs; to let Lean search the context for "the code is
  loaded" once the memory had stores in it; to let it see by
  definition that two folds over the bytes are equal; to ask the
  decision procedure about a statement with variables in it; to give
  linear arithmetic a fact about a 32-bit value next to `2 ^ 32`. The
  cure is the same every time: rewrite with a lemma, and keep
  definitions closed. A tool for this needs that discipline built in.
- A tactic that is given to the simplifier to prove side conditions can
  fail in a way that is logged as an error while the side condition
  counts as proven. It was seen at once, as an error and as a goal that
  had become false; and the list of axioms at the end would show it.
  The list is printed for every theorem here for that reason.

## Repeating it

```sh
(cd ../../proofs && lake build)   # the specification and the model
./check.sh                        # checks every proof here, under two minutes
./build.sh                        # compiles and links again, writes the Lean data again
```

`build.sh` also reads `images_intact` from the kernel of the system
`check`, if `cargo xtask qemu riscv32-virt` has built it.

`check.sh` needs only Lean, as `proofs/` has it. `build.sh` also needs `riscv64-elf-gcc` and
a `clang` with the RISC-V back end (on macOS: `brew install
riscv64-elf-gcc llvm`). Other versions of the C compilers will give
other bytes; then the generated files under `lean/MC/Image/` change, and
whether the proofs still pass is the interesting question.
