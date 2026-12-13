# ADR 0031: The tools are qualified by the project itself

Date: 2026-12-08. Status: accepted as the plan. Step 1 is written
(`docs/verification/tool-qualification.md`). Step 2 is done as far as it was planned
(`docs/verification/compiler.md`, 2026-12-09). Of
step 3 the survey is done, the first function is proven as bytes, and so
is a function of a real kernel image, with loops and memory
(`experiments/machine-code/`). Step 3 is paused since 2026-12-13
(see the end of stage 4). It adds to ADR 0008 and takes nothing back.

## TL;DR

DeRTOS will not rely on somebody else's certificate for its compiler, and will not leave the question to each product either. It qualifies its tools for its own use, in three steps. First the paperwork: every tool classified, a plan, a tool manual. Then validation: the compiler's own tests and tests of our own, run on our three targets with our settings. Last, as research and as the step that matters most: take the compiler out of the argument altogether, by checking the bytes of the image against the specification. That check does not know what language the bytes came from, so it is meant as a method for embedded software in C and C++ as well. No certificate comes of this; an assessor still has to accept the evidence. As of 2026-12-08 the first step is written. For one small function the three different machine codes that three compilers made from Rust, C and C++ are proven against one specification, and so is a function as it stands in a kernel image, with its loops and its stack frame. Two functions of the proven core are proven in that image against the models that Aeneas made of their sources, with the table of tasks in memory; one of them ends in a jump to the other, and its proof uses the theorem about the other's bytes. `memset`, which the compiler brings into every image, is proven too, with its three loops that store, and so is a function of the kernel outside the core that calls it, with the call taken by the theorem about `memset`; `memcmp` and, for areas that lie alike in a word, `memcpy` are proven as well, and with them a function that has a frame of its own and calls both, `Twice::get`, and its caller `saved`. The processor model under those proofs is still a small hand-written one. Code without a loop is walked through by a tactic; what holds each time round a loop, and how the data lies in memory, is written by hand. For the kernel's entry a tool now finds the loops in the image and writes a theorem and its proof for 30 of the 31: that the loop ends and changes only the registers and, where it stores, the bytes that the theorem names, not what it computes. Three of them call functions, which the proof passes by a theorem of each function. A walk by hand uses these theorems and those of the functions, through 325 instructions of the entry with seven loops and four calls. A later search, which finds each loop's proof again at every build, reached every loop of the proven core in two kernels; step 3 is paused since 2026-12-13, its experiment kept as a record.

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
  11 of the second, 10 gaps, and an eleventh since 2026-12-09. The
  clauses are still from memory (its gap G1), and the gaps that are
  small pieces of work of their own (G5 to G11) are open.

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

#### Stage 1, the survey (2026-12-08)

What follows was read in the projects' own repositories and papers on
that day, and is marked where this project tried it itself.

- **RISC-V has a model that Lean can use.** The official model (Sail,
  BSD-2-Clause) covers RV32IMAC, machine and user mode, traps and
  physical memory protection, and its compiler writes Lean. Every use
  that was found is for 64 bits. Tried here: the released compiler
  (0.20.3) cannot translate the model's release 0.17; the compiler built
  from its source (commit `e9e7eb3`) writes the 32-bit model in seven
  minutes: 180 files, 183 000 lines. Lean (4.34.1) then rejects two of
  the files at three places, each time because a line was broken where
  Lean's layout rules do not allow it. With those places repaired by
  hand the whole model builds, in about six minutes on eight cores, no
  process above 3 GiB.
- **The model brings axioms of its own**: 75, all in one hand-written
  file, for what it leaves to the platform (the terminal, reservations,
  random bits, floating point). They state no fact, they name functions
  without a definition. Tried here: every theorem that mentions the
  model's `execute` depends on such axioms, because that is one
  definition for all instructions.
- **Its Lean support library has no licence** (`rems-project/lean-sail`).
  Asked upstream on 2026-12-08 (its issue 28). Until that is answered
  nothing in this repository depends on it (ADR 0006).
- **The Arm M profile has no open model** that a machine can read, in
  any proof assistant; the published ones are for the A profile.
- **What was done before.** Proven compilers do not compile this kernel
  (CompCert: C, and not open source for every use; CakeML and Bedrock2:
  languages of their own). The checkers for LLVM's back ends cover
  neither of our targets. The pattern that fits is the one of seL4's binary
  verification, in one proof assistant: prove the image against the
  functions that the proofs are already about. In 2026 several projects
  proved RISC-V machine code against the Sail model inside Lean, with a
  lemma for every instruction form and no solver.
- **What a proof may rest on.** Since Lean 4.29, `bv_decide` adds one
  axiom for each call, which says that Lean's own checker accepted the
  solver's certificate when it was run as compiled code. No way was
  found to have the kernel check it instead. Seen here: the axiom is named
  `…._native.bv_decide.ax_…`.
- **No second compiler for Rust** builds our targets today.

Decided by the project's owner on 2026-12-08, as recommended:

1. `bv_decide` is used while a proof is developed, and no proof that
   is kept depends on it; the rule of three axioms stays. Whether a
   narrow exception is worth it is decided when the experiments show
   how many facts need it.
2. For Arm the project writes its own model of the instructions that
   the images use, checked by tests, and says in the assurance case
   that this is less than the RISC-V model. Arm is to be asked for a
   machine-readable specification of the M profile.
3. Whole kernel entries are proven, with the build as it is; marking
   functions so that the compiler keeps them apart comes only if the
   experiments show that it is needed.
4. The model's own axioms become a listed, reviewed exception when the
   model is used, or the model is cut down so that they do not occur.

#### Stage 2, the first function (2026-12-08, in work)

`experiments/machine-code/`, with what it shows and what it does not.
`checksum::with` was compiled by `rustc`, by `clang` and by `gcc` from
Rust, C and C++. Three different machine codes came out: `rustc` and
`clang` gave the same 38 bytes for all three sources, `g++` a loop with
other registers, and `gcc` for C a table of 256 words in place of the
loop, between two reversals of the bits. For all three Lean proves one
statement about the bytes (they return the checksum of the
specification, and leave memory and the kept registers alone), with
the three axioms, and for the Rust image also that it returns what the
Aeneas model returns. Checking all of it takes about a minute.

What it says about the decisions above: no fact needed `bv_decide`, so
the first decision costs nothing so far. And the table version needed
sixteen lemmas about the compiler's method that the loop versions did
not: a proof of machine code has to follow whatever the compiler
thought of, which is the argument for proving against the model of the
source where there is one, and for a build that keeps the compiler
from such ideas where there is none.

The hand-written machine of the experiment is tied to the Sail model
for a beginning, outside the repository while the model's support
library has no licence: reading and writing a register, and seventeen
of the machine's thirty-one forms of instruction (of the thirty-one,
seventeen occur in the five images; seven were added to read the function that
contains the checksum in a real kernel image, one for the functions of
the core, two for `memset` and four for `memcpy`). The lemmas about the
registers, the instructions with a constant and `lui` rest on the
three axioms. Those for the instructions on two registers and for the
shifts list nine and five of the model's own axioms although none of
those instructions uses one: the model defines a group of instructions
in one function, and those groups also contain floating-point and
atomic instructions. Any statement about the model's whole step lists
70 of the 75. So the fourth decision is needed, and the exception has
to be read once for all of them.

Open in this stage: the rest of that tie (loads and stores, branches
and jumps, with the model's program counter, memory and settings;
decoding; the model's step).

#### Stage 3, loops and memory (2026-12-08, a first function)

In a kernel image the compiler inlines `checksum::with`, so the function
of stage 2 does not exist there. Where it went, in the kernel of the
system `check` for RISC-V, is `images_intact`: 93 instructions with four
loops inside one another, a frame on the stack, and bytes read from the
images. That function is proven as it stands in the image
(`experiments/machine-code/lean/MC/Proof/Kernel.lean`): given a table
of regions, it answers yes exactly if every region of code holds an
intact image, where intact is stated as in ADR 0022 and the checksum is
the specification of the proven core; it changes no memory but 32 bytes
of its own frame and no register that a function keeps. Three axioms,
no solver, half a minute to check.

What it took: the machine learned to write memory (seven more forms of
instruction); three inductions for the loops over bits, bytes and
regions; and one fact carried from region to region, which registers
and which bytes of the frame the code for a region may change. The
first version cut the code into 19 blocks without a loop inside and
stated each of them: about 1000 lines of Lean. The second, of the same
day, states none. The tactic finds the lemma for each instruction by
the program counter and walks until it reaches an address that it was
told; it splits at a branch that it cannot decide; and a loop is stated
with the state that it leaves, written out, so that the walk goes on
from there. The code for one region is then one walk with four ends.
About 640 lines are left. Written by hand for these 248 bytes are what
the loops leave, what holds from region to region, and what the code's
last comparison has to do with an intact image.

What it says about the stages to come:

- **Memory was not the hard part.** With the frame as "stack pointer
  plus a constant" the questions about two places are questions about
  two constants, and the rest is one assumption in the statement: the
  frame holds none of the code, the table or an image. In a whole
  kernel entry that assumption has to come from the layout that the
  generator writes, as a checked fact.
- **The statement is about memory, not about Rust.** That a region is
  20 bytes with its size at 12 was read off the machine code, and
  nothing in this proof checks it against Rust's view of a region,
  because there is no model of this function. (For a function of the
  core the layout is checked; see below.)
- **There was no model to prove against.** `images_intact` is shell
  code; its specification was written for the proof, after the source.
  For the core there is the Aeneas model, and the chain of this ADR;
  for the shell every such proof needs a specification of its own
  first.
- **The loops are the cost.** A stretch without a loop needs nothing
  written. What is left by hand is tied to these bytes all the same:
  the statement of a loop names its addresses and registers, and the
  next build of the kernel moves them. A tool has to find the loops
  (the branches back), and has to be told, or take from the proofs of
  the source, what holds each time round.

A second function of that image is one of the proven core that the
compiler kept as a function: `kernel::set`, 36 instructions that read
and write the table of tasks (`lean/MC/Proof/KernelSet.lean`). It is
proven against the model that Aeneas made of its source: the bytes do
to the table in memory what the model does to its table, and leave the
model's effect. This is the chain of this ADR with data in memory, and
it needed what the statement above still lacked:

- **The layout as a hint that the proof checks.** The proof defines
  where the state and the kept notifications of a task are and which
  number stands for which state. Nothing of that is assumed; it is what
  ties memory to the model's values, and a wrong offset or number makes
  the proof fail. A first guess at the numbers did fail: the compiler
  leaves a gap in them, and the code relies on the gap. The definition
  covers what `set` touches, and grows with every function proven.
- **Areas that lie apart.** With the table and the room for the result
  there are two areas beside the code. That two areas lie apart is two
  inequalities, and arithmetic decides whether a load sees a store.
- **The compiler built the function for the system.** The length of the
  table is a constant in the code. The theorem is about a table of two
  tasks; another system is another theorem, by the same script if the
  layout holds.

A third function is `kernel::fault` (`lean/MC/Proof/KernelFault.lean`),
41 instructions that the compiler made of three functions of the source:
the task is stopped, the table is gone through for the tasks that wait
for it, and what the fault means is done, which can end in a jump to
`set`. It is proven against its model in the same way, and shows three
things more:

- **A theorem about bytes used in a theorem about bytes.** Where the
  code jumps to `set`, the proof does not walk through `set` again: it
  shows that the machine is in a state of which the theorem about the
  bytes of `set` speaks, and takes that theorem's result. This is how a
  whole kernel entry will have to be proven, function by function.
- **A function in an image can be less than the function in the
  source.** The source checks that the task is one of the table; the
  bytes of `fault` do not. They are called from one place in this
  image, and the compiler dropped the check. So the theorem assumes a
  task of the table, and it has to: for another number the model fails
  and the bytes write outside the table. Whoever proves the caller owes
  that assumption.
- **A number of the model is as wide as the machine the model is for,
  and the model leaves that open** (32 or 64 bits). The relation between
  memory and model therefore says that a word holds the number, not the
  number modulo 2^32: with the weaker relation the statement about
  `fault` would be false, for a task that waits for task 2^32 + 1 while
  task 1 is stopped.

A fourth function is one that no source of this repository contains:
`memset`, from the compiler's own library, 35 instructions with three
loops that store bytes and words as often as a register says
(`lean/MC/Proof/KernelMemset.lean`). There is no model by Aeneas for
it; its statement is said of memory directly. What a storing loop
leaves is one definition, memory with an area filled, and the theorem
gives the whole state at the return address: the area filled, five
registers changed, nothing else. That is the form a caller's proof
needs for a call that returns. It also shows what the method is for
beyond the core: the compiler's library is in every image, is trusted
like the compiler, and is covered by none of the proofs of the source.
One assumption of the theorem is proven to be needed: an area of fewer
than sixteen bytes that ends exactly at the top of the address space
is not written. No object of Rust or C ends there, so this is a
condition on the caller and not a fault.

`memcmp` (12 instructions) and `memcpy` (123) are proven in the same
way (`lean/MC/Proof/KernelMemcmp.lean`, `KernelMemcpy.lean`), because
the kernel's entry calls them: `memcpy` in 41 places of this image. The
theorem about `memcpy` covers areas shorter than sixteen bytes and
areas that lie alike in a word. For other areas the code takes a way of
its own, 75 of the 123 instructions, which puts each word together from
two; that way is open.

`Twice::get` for the registers of a task (REQ-KRN-004; 50 instructions,
`lean/MC/Proof/KernelGet.lean`) is the first proven function with a
frame that calls others: a loop, two calls of `memcpy` and one of
`memcmp`. Its theorem says that it returns the value exactly if every
byte of the second copy is the byte of the first, inverted, and that
memory is as it was but for the result and 272 bytes below the stack
pointer, which is what a caller needs to know of a frame. The proof is
two halves that are joined by what is known of the state between them,
not by that state written out.

`Kernel::saved` (36 instructions, `lean/MC/Proof/KernelSaved.lean`)
calls it, and its proof takes the call with that theorem: the registers
that `saved` stored in its own frame before the call are read back
unchanged, because the theorem about `get` says so of everything above
its frame. One of the three ends of `saved` does not return: if the two
copies do not fit, the machine is at the board's `halt` with the reason
"state corrupt".

A fifth function is outside the proven core: `dertos_kernel::started`,
which prepares the registers of a task (REQ-TSK-001), 62 instructions
(`lean/MC/Proof/KernelStarted.lean`). The compiler has put the board's
`start` into it, which contains unsafe code, and it calls `memset`. Two
things are new. It is the first call that returns: where the machine
reaches `memset`, the proof takes the theorem about the bytes of
`memset` and walks on from the state that this theorem gives. And it
is the first function without a model: what it has to do is written in
Lean after its source, so here the statement is read by a person
against the source, where for the core it is the model that Aeneas
made. That is what the shell will need (stage 6); unsafe code is no
obstacle to this kind of proof, because the proof is about the bytes.
The loop of this function runs as often as a register says, and is
proven by induction over the table that it searches.

Open in this stage: a function of the core with a loop whose count is
not a constant, against its model (`pick_next` is inlined into the
kernel's entry, which is the subject of stage 4); how the assumptions
about where things lie carry through more than two frames; the way
through `memcpy` for areas that do
not lie alike in a word; the whole layout of a task; the frame's place
from the layout of the system; the statements of the loops from a tool
or from the proofs of the source (a first tool reads from the image
where the loops of a function are and what they write; the kernel's
entry has 31 of them in 2081 instructions).

#### Stage 4, begun: the kernel's entry, and its loops from a tool (2026-12-09)

The kernel's entry, `dertos_trap`, is in Lean as data: 5972 bytes, cut
into 24 pieces, because Lean's kernel pays for every byte of an array
each time it reads one. 2068 of its 2081 instructions have their lemmas;
the other 13 are instructions that the small machine does not have
(writes to the registers of the memory protection, `ebreak`).

A tool, `tools/loops.py`, finds the 31 loops in the image and writes a
theorem with its proof for each one that stores nothing, calls nothing,
has no loop inside and leaves to one place: the loop ends, and the state
after it is the state before it but for the registers that the theorem
names. 19 of the 31 have such a theorem, 12 by an induction that the
tool writes and 7 by walking round. Lean checks them, within the three
axioms, and refuses each of the 19 with a register left out. Nobody
wrote an address or a line of proof for them, so a new build costs a
run of the tool and no reading.

What these theorems are not: they do not say what a loop computes; the
twelve loops that store or call have none; and no proof goes through the
entry yet, so nothing uses them. One of them is about the loop that
reads the time, which in a machine whose memory changes only by stores
says nothing about a timer.

Later the same day, two things more.

The tool has a form for loops that store: every store goes through one
register that the loop moves by a constant once a round, and the theorem
names the bytes of so many such steps and assumes that the code is none
of them. Four loops of the entry are of that kind, so 23 of the 31 have
a theorem now. Lean refuses 27 wrong statements: each of the 23 with a
register left out, and each of the four with the bytes of one round left
out. Of the eight loops without one, three call a function, two leave to
more than one place, one has a loop inside, one has an instruction that
the machine lacks, and one stores through a register that it does not
move itself.

And the theorems are used for the first time. A proof written by hand
walks through 124 instructions of the entry, the check of the kernel's
state and the search for the task to run, with five loops. It shows that
the machine comes out at one of two places and can have changed nothing
but eleven registers and 52 bytes of the frame. What it found:

- **A theorem of the tool is cheap to use.** One that walks round costs
  nothing. One that counts costs a line where the count is in the code,
  and a fact about the data where it is not: the loop over a table
  whose length is in a register needs that length to be below 2 ^ 29.
  The walk assumes that; it should come from the description of the
  system.
- **A loop with a loop inside is a few lines by hand**, once the inner
  one has its theorem. The tool could write them, if it found what the
  inner loop counts from.
- **A wrong statement that Lean accepts can be a right one.** One of six
  changed statements of the walk passed: an assumption about a flag was
  not needed, and is gone.
- **What nothing is known of splits the walk.** The theorems leave the
  registers of a loop open, so every later branch on one goes both ways.
  It stays small here, eight ways through the loop with a loop inside
  and four at the end of the walk, because every theorem gathers its
  ways into one state again. The whole entry will need that at every
  join, or loops that say more.

It is still no statement of what the code computes.

A third step, the same day: the tool states every loop of the entry that
calls nothing and that the machine has every instruction of, 27 of the
31. What it took:

- **Several places to leave to.** The theorem says that the machine
  comes to one of them. The largest loop leaves on twelve ways, eleven
  of them jumps to one place, so it leaves to two.
- **Stores that go through a register which the loop does not move.**
  The tool follows each register back, through copies and constants
  added, to a register of the state in which the theorem begins, and
  names the bytes that the stores through it span. This is an upper
  bound on what is written, and enough for a walk to go on.
- **A loop inside.** The walk of the outer loop stops at the inner one
  and goes on by its theorem. What the inner theorem assumes of its
  count becomes an assumption of the outer one, said of the registers
  at its start and guarded by the branches in front of the inner loop.
  The tool now writes the theorem that was written by hand a step
  before, and the walk uses the tool's.
- **Ways that multiply.** A walk round a loop goes every way through
  the second round once for every way through the first: twenty ways
  became four hundred, and Lean did not finish. So a third form of
  proof has a theorem for every round, from the head of the loop, and
  each goes on by the next where it comes to the head again. The rounds
  are told apart by the constants that the tool knows at the head. Two
  loops are proven so. This is the join that the walk through the whole
  entry will need, found at the first place that needed it.
- **Arithmetic over everything at hand.** That a store does not go into
  the code was shown by linear arithmetic, which reads the whole
  context each time. With a lemma for the usual case, a comparison of
  two constants, a walk with stores is ten times as fast (150 seconds
  to 15 for one round of the largest loop).

Lean refuses 37 wrong statements of the 27 theorems: a register, some
bytes, a place to leave to or the assumption about an inner loop left
out. The four loops without a theorem call a function (three) or print
with `ebreak` (one). The next step for them is the same as for the walk
from the first instruction of the entry: theorems about the functions
that are called, used at the call.

The kernel of a second system was the test of whether this is fitted to
one image. It was: that system has five tasks, its loops over the tasks
count where those of the first end on a flag, and the first run gave 20
of 27 with three loops refused that the forms were meant to cover. Two
needed little (stores on some ways only in a loop that counts, and a
loop inside a loop that counts) and are done: 22 of 27, 30 wrong
statements refused. One is open: the largest loop there stores through
the sum of two registers, one of them its counter, and the tool follows
a register through copies and constants only. What this says about the
method: a form of statement is found on one build and has to be tried on
another before anything is claimed of it, and the tables of a system
change which form a loop needs.

A fourth step, the same day: calls. A function is passed like a loop, by
a theorem that gives the state behind it as the state in front of it
with some registers written and some bytes rewritten, at the return
address. Four functions of the kernel have one now. For `memcpy` and
`Twice::get` it follows from the theorem that says what the function
does. `Kept::new` and `Kernel::read` have no loop, and for them it is a
walk on every way to the return. The tool has a table of the first
three, and states and proves the three loops of the entry that call. So
30 of the 31 loops have a theorem, and Lean refuses 46 wrong statements
of them; the one loop left prints. What it took:

- **What a function assumes becomes an assumption of the loop**, said of
  the registers at the loop's start, for every time that the function is
  called: that its code is loaded and is none of the bytes left open,
  that an area does not wrap, that two areas lie apart or lie alike in a
  word. The tool leaves out what is arithmetic, which is whatever is
  about two addresses at constant distances from one register.
- **The tool goes round a loop with the machine**, as long as constants
  decide the branches. A loop that goes round twice on a flag gives
  `memcpy` other addresses the second time, and the theorem has to name
  both.
- **The bytes are compared.** A function's theorem is about its bytes at
  its address. Before the tool uses one it checks that the program has
  those bytes there. In the second system the functions lie elsewhere,
  so its three loops that call have no theorem, and the count there is
  22 of 27 as before.
- **Three times Lean computed where it was meant to compare.** A tactic
  asked whether two things are the same by what they are defined to be,
  and Lean began to count up to a 32-bit number: when a goal was
  compared with a fact about other addresses, when an equation about a
  signed comparison of an unknown word was among the facts, and when an
  area at a constant address was tried as an area at a distance from an
  address. The error is one that the alternatives of a tactic do not
  catch, so what should have been tried next never was. Each now
  compares what is written.

And a longer walk by hand. From `0x80004bba` it goes through 325
instructions of the entry, with seven loops and four calls, to where the
first walk ends or to one of four places where the kernel gives up; it
can have changed 23 registers and five areas of memory. It assumes of
the state at its start what the theorems on its way assume: that the
code is none of those areas, that the frame does not run past the end of
the memory, that the stack pointer and one address are multiples of
four. Nine wrong statements of the two walks are refused. What it found:

- **A theorem says of a register that it writes only that it holds some
  value.** The loop in front of this walk has straight code before it
  that puts two addresses of the frame into registers. Its theorem
  begins with that code, and so forgets them; the walk needs them, and
  begins behind that loop for this reason. For a walk through the whole
  entry the theorem of a loop has to say what the code before it leaves
  in a register, where the tool knows it.
- **A state has to be in order before a walk goes on.** Behind a theorem
  that leaves bytes open, the area is written with the state in front,
  which is the whole walk so far. Left like that, the walk did not end
  in ten minutes; brought into order first, it takes twenty seconds.
- **A check that does not end is no refusal.** One wrong statement,
  four bytes fewer in one of the five areas, was counted as refused
  because its time was up: the arithmetic that has to say no is about
  one byte and five areas that may each wrap round the end of the
  memory. That is no evidence. The tools that try wrong statements now
  count a refusal only when Lean has ended and said no, and fail their
  run when a check does not end; the counts in this record were taken
  again that way. The case is not among the nine.

Between this walk and the first instruction of the entry stand two
calls: of `mirror`, which is not proven, and of `memcmp`, which is
proven but not in the form that a walk passes. Behind the walk stands
the call of `images_intact`, of which the same holds. And the entry
loads addresses from the kernel's state, of which a walk from the first
instruction has to know or assume something: the theorem that a walk
passes `memcpy` by says where it writes and not what.

What these stages cost was weighed on 2026-12-09. The proofs are about
one image and largely by hand; those that say what code computes cover
about a tenth of the kernel's entry. Stage 4 is not continued in this
form. A spike tried the other direction (`lean/MC/Gen/` in the
experiment): code made from the model that Aeneas gives, in a form whose
translation to instructions is proven once, with nothing trusted that
makes it. For a function that only computes the proof is routine. For a
function that writes the table of tasks it needed as much work by hand
as the proof about the compiler's bytes, and no generator was built. The
spike ended there. What would have to exist first is lemmas, made for
every type, about how it lies in memory. Whether step 3 goes on, and in
which direction, is open.

#### Stage 4 again, by search; paused (2026-12-09 to 2026-12-13)

Taken up again on 2026-12-09 with another question: can the proof be
found again at every build, by a search that nobody has to guide, with
the model that Aeneas made of the source and the compiler's debugging
information as hints, and Lean as the judge of each candidate? For
loops it can: every loop of the proven core in the entries of two
kernels (19 and 15) is proven against the model's loop, the straight
code before each is joined to it, and each is joined with what the
core's proofs say of its function; every wrong candidate is refused.
Tools then joined stretches of the entry, functions that call others,
and the inlined run-time check, up to where the entry has decided
whether the stack pointer of the task that ran is inside its stack.
The experiment's README has the account and the numbers.

Paused on 2026-12-13, by the user's decision on my recommendation. The
last steps each covered one more stretch of the one entry, and nearly
each needed a tool of its own (twenty in all): the rule against text
written by hand for each loop held in its letter, but a tool for each
stretch does not carry over to other code. The part of the entry still
open, where the event is decoded and the core's `step` runs, is the
largest. And even a whole entry would rest on the hand-written
processor model, whose tie to the official RISC-V model is partial and
outside the repository. The experiment stays as it is, with its checks,
as a record and as material for a paper; nothing in the product
depends on it. If it is taken up again, the open questions are a
general way through code that the compiler has mixed from several
functions, and the processor model tied to the official one.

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
