# Machine code against a specification: the first experiments

Stages 2 to 4 of step 3 of ADR 0031. Not part of `cargo xtask ci`;
nothing in a shipped image depends on it. Paused on 2026-12-13 and kept
as it is, as a record and as material for a paper; ADR 0031 says why.
The proofs are about the images whose bytes are in `lean/MC/Image`, and
`check.sh` checks them as before. The kernel has changed since: from
2026-12-14 on it has no function `images_intact` any more (ADR 0026), so
`build.sh` can read the kernels only from a build of an earlier commit.

## TL;DR

One function of the proven core, `checksum::with`, was compiled for RISC-V by five compilers from Rust, C and C++ sources. Three different machine codes came out, one of them with a table in place of the loop. Lean proves about the bytes of all five results that they compute what the specification says, with no axiom but the three of Lean's logic and without a solver, and about the Rust result also that it returns what the model returns that Aeneas made of the source. The statement names no language and no compiler. The same is then done for a function as it stands in a real kernel image, `images_intact` with the checksum inlined: 93 instructions, four loops inside one another, a frame on the stack, bytes read from the images. Lean proves that these bytes answer yes exactly if every code region of the table they are given holds an intact image. A third subject are two functions of the proven core that stand on their own in that image, `kernel::set` and `kernel::fault`, which read and write the table of tasks: Lean proves that their bytes do to the table in memory what the models that Aeneas made of the sources do to their tables. `fault` ends in a jump to `set`, and its proof uses the theorem about the bytes of `set`. How a task lies in memory is the compiler's choice; the proofs take it as a hint and check it. A fourth subject is code that nobody here wrote: `memset`, which comes with the compiler and is in every image. Its 35 instructions have three loops that store. Lean proves that they fill the bytes they are asked to fill and change nothing else, and also that they write nothing at all if fewer than sixteen bytes end exactly at the top of the address space. A fifth is a function of the kernel outside the proven core, `started`, which prepares the registers of a task, contains unsafe code of the board, and calls `memset`: Lean proves that its 62 instructions return what its source says, and the proof takes the call with the theorem about `memset` and goes on after the return. Two more functions of the compiler's library are proven as well: `memcmp`, and `memcpy`, which the kernel calls in 41 places, for two areas that lie alike in a word or are shorter than sixteen bytes. A sixth subject is the function with which the kernel reads what it keeps twice, `Twice::get`: 50 instructions with a frame of 272 bytes, a loop and three calls of those two. Lean proves that it returns the value exactly if every byte of the second copy is the byte of the first, inverted, and that it changes nothing but its frame and its result. The function that calls it, `saved`, is proven with that theorem: it gives the registers of a task, or halts the system if their two copies do not fit. The small processor model that the proofs use is hand-written; tying it to the official RISC-V model has begun, with the registers and seventeen of its thirty-one forms of instruction. A stretch of code without a loop needs no statement of its own any more; what holds each time round a loop, and the statement at the end, are still written by hand. A first tool takes a part of that: for the kernel's entry, 2081 instructions with 31 loops, it finds the loops in the image and writes for 30 of them a theorem and its proof that the loop ends and changes nothing but the registers it names and, for the ten of them that store, the bytes it names; among them a loop with a loop inside, three that leave to two places, and three that call functions, which the proof passes by a theorem of each function. The one loop left prints, which the machine has no instruction for; on the kernel of a second system the tool reaches 24 of 27, after a further tool moved the proofs of the functions there, written for the bytes of the first kernel, and Lean checked them against the bytes of the second; one loop there is beyond the tool, and one that calls has no proof that Lean accepts in its time. Lean checks them, and refuses the same statements with a register, some bytes, a place to leave to or an assumption left out. A walk uses these theorems and those of the functions: through 325 instructions of the entry with seven loops and four calls, it shows where the machine comes out and what it can have changed. What the loops of the proven core compute is found by a second tool, by trying: for each of them in two kernels (19 and 15) it writes a theorem that the machine's loop returns what the model's loop returns, and a third tool joins the straight code before each loop to it, so that the theorem is about the model's function and begins before the registers are set. Each of those theorems is then joined with what the proofs of the core show of that function: the machine arrives with a value of which the core's specification holds. A fourth tool connects stretches along a function of the model that calls several functions, through the branches, stores and arithmetic between them: both arms of `idle::rest`, in both kernels. A fifth joins a stretch that changes a table with the stretches that read it afterwards (three calls in the middle of `kernel::decide`). In the second kernel, where that table has five entries, the compiler left one of the three as a function that is called: a sixth tool proves that function from its first instruction to its return against the model's function, and each of its four calls in the form of a stretch; the call between the stretches of `kernel::decide` is joined with them, so the chain is proven in both kernels. In a third kernel a seventh tool proves functions whole, from the first instruction to the return with the frame and the saved registers: `idle::rest`, and the run-time check of the kernel's state, `kernel::consistent`, which calls `most_urgent` and uses its theorem at the call; Lean joins the check with its specification, so the machine answers yes exactly when the state is consistent. In the kernels of two real systems the compiler put that check into the kernel's entry; the tool proves that copy too, from its first stretch to the place where the entry goes on, which is the rest of the entry exactly when the state is consistent and the halt otherwise. A further tool joins it with the code before it, which reads the check's arguments from the two copies in which the kernel keeps them: from the first read on, the entry goes on exactly when both values are intact and the state is consistent, and enters the board's halt otherwise. A further tool goes on from there, in both systems, through the moving of the task table and the periodic check of the images and saved registers, to where that check ends or the board halts, and joins it with the theorem before. A last tool goes on to where the entry has saved the registers of the task that ran and asked the core whether its stack pointer is inside its stack: the machine goes where the core's answer says; joined with the theorems before, this holds from the first read of the check's arguments on.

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

Lean reports the same three axioms. Checking everything takes about two
minutes, this proof half a minute of it.

### Two functions of the proven core, with their data in memory

`images_intact` is shell code, with no model to prove against. In the
same image two functions of the proven core stand on their own. The
first is `dertos_core::kernel::set`, which sets notifications for a task (94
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

"Lies at" is a definition (`TaskAt`, `TableAt`, `EffectAt` in
`lean/MC/Proof/Layout.lean`, 150 lines): a task is 80 bytes; the number
of its state is eight bytes at 24, 0 or 1 for a task that waits for a
message (without or with a time limit), 2 for runnable, 3 for sleeping,
4 for faulted, 6 and 7 for the two states of sending; the task that a
sending task has sent to is the word at 32; what its fault means is a
number at 56 (0 nothing, 1 the safe state, 2 a report), with the
supervisor and the bits in the next two words; its kept notifications
are the word at 72. An effect is a number (0 for nothing, 2 for a
notification, 5 for the safe state) and, for a notification, the task
and the bits in the next two words. All of this is the compiler's choice
for this build. None of it is assumed.

Three axioms, six seconds, about 260 lines.

The second is `dertos_core::kernel::fault`, which stops a task. In the
source it is three functions: the task has faulted; the table is gone
through, and every task that waits for the stopped one continues; and
what the fault means is done, which is nothing, the safe state, or
notifications for a supervisor, set by `set`. In the image the compiler
made one function of the three, 120 bytes and 41 instructions, which
ends in a jump to `set`. The statement (`fault_agrees` in
`lean/MC/Proof/KernelFault.lean`) is that of `set_agrees`, for the model
of `fault`, with one assumption more: that the bytes of `set` are in
memory where they were linked, apart from the table and the effect.

Where the code jumps to `set`, the proof does not walk through `set`
again. It shows that the machine is then in a state of which the theorem
about the bytes of `set` speaks (the table as `fault` has left it, the
supervisor in `a2`, the bits in `a3`), and takes what that theorem says.
The proof has the parts of the source, though the bytes are one
function: `stops` against the specification's `stop`, `reports` against
its `reported`.

Three axioms, eleven seconds, about 380 lines.

What "the proofs check the layout" is worth was measured
(`tools/layouts.py`): 22 wrong layouts, each the definitions with one
thing changed, against the two proofs. The proof of `fault` builds on
that of `set`, so it was asked only where `set` did not object.

| Wrong in the layout | Rejected by |
|---|---|
| state: sending 6 -> 5 | `set` |
| state: awaiting 7 -> 5 | `set` |
| state: sending 6 <-> awaiting 7 | nothing |
| state: faulted 4 -> 5 | `set` |
| state: runnable 2 <-> sleeping 3 | `set` |
| state: runnable 2 -> 8 | `set` |
| state: sleeping 3 -> 1 | `set` |
| state: sleeping 3 -> 9 | nothing |
| state: receiving with a limit 1 -> 8 | `set` |
| state: receiving 0 <-> receiving with a limit 1 | nothing |
| task: state at 24 -> 16 | `set` |
| task: partner at 32 -> 36 | `fault` |
| task: fault policy at 56 -> 52 | `fault` |
| task: notifications at 72 -> 68 | `set` |
| task: 80 bytes -> 72 | `set` |
| policy: stop 0 <-> halt 1 | `fault` |
| policy: report 2 -> 1 | `fault` |
| policy: report 2 -> 3 | nothing |
| policy: supervisor <-> bits | `fault` |
| effect: notification 2 -> 1 | `set` |
| effect: halt 5 -> 4 | `fault` |
| effect: task <-> bits | `set` |

Eighteen are rejected. The four that pass change what neither function
can tell apart: both treat the two states of sending alike, and the two
of waiting for a message; neither reads the time of a sleeping task, so
its number only has to differ from the others; and `fault` takes every
number but 0 and 1 for a report. A proof of a function that tells them
apart will check them. A first version of this experiment was wrong in
an instructive way: the proof of `set` then named the places of the
partner and of the fault policy, which its code never reads, so it
"rejected" wrong places for them, for no reason in the bytes. A proof
now names only what its code touches, and takes the rest from lemmas of
the layout ("no word from 32 on has changed").

### A function that the compiler brought

`memset` is in no source of this repository. It comes with the compiler
(the crate `compiler_builtins`), the compiler calls it where a source
sets memory to a value, and its bytes are in every image: 35
instructions at `0x80006c60` in this one. No model by Aeneas exists for
it, and none is needed: what it has to do can be said of memory
directly (`lean/MC/Proof/KernelMemset.lean`).

The code stores single bytes up to an address that four divides, then
whole words, then the bytes that are left; for fewer than sixteen bytes
it stores bytes only. So it has three loops, and each of them writes
memory, as many times as a register says. What such a loop leaves is
said with one definition, `fill`: the state in which the `n` bytes from
an address on hold one byte. A loop's statement is then one state
again, as for the loops that only compute: "from here, with `k + 1` in
`a5`, the machine comes to the state that is this one with `k + 1`
bytes filled from the address in `a6`, `a5` zero and `a6` moved on".
The proof is an induction over `k`, and each step is a walk once round
and a lemma: a byte stored and the bytes after it filled is one byte
more filled.

The theorem about the whole function, `memset_bytes`: with `n` in `a2`,
the area below the top of the address space and apart from the code,
the machine comes to the return address in the state

    fill (a0) n (the low byte of a1), with a2, a3, a4, a5, a6 changed

and that is all: every other register, and every byte outside the
area, is as it was, because the state says so. A caller's walk can go
on from that state, which is what a call that returns needs. Four
ways lead through the code (nothing to do; fewer than sixteen bytes;
an address that four divides; one that it does not), and the last
joins three areas into one.

Two things about arithmetic had to be told to Lean: the byte in the low
end of a word, times `0x01010101`, is that byte four times (checked for
all 256 bytes), and the masks `& 3` and `& -4` are a remainder and a
rounding. The machine got two forms of instruction, `mul` and `bgeu`.

Three axioms, six seconds, about 250 lines.

### Two more that the compiler brought: `memcmp` and `memcpy`

The kernel image calls `memcpy` in 41 places, `memcmp` in three and
`memset` in three. A proof of the kernel's entry needs a theorem for
each, so the other two are proven as `memset` was
(`lean/MC/Proof/KernelMemcmp.lean`, `lean/MC/Proof/KernelMemcpy.lean`).

`memcmp` is 12 instructions: one loop that reads two areas a byte at a
time and stores nothing. What it returns is written as a function of
memory, `differ`: zero, or the first byte of the one area that differs
minus its counterpart; a lemma says that this is zero exactly if the
areas are equal. The theorem `memcmp_bytes` gives the state at the
return address: that value in `a0`, four other registers changed,
memory as it was. Two axioms, five seconds, about 140 lines.

`memcpy` is 123 instructions: two at the name that callers use, which
jump on, and 121 behind them with four loops. Like `memset` it copies
single bytes up to an address that four divides, then whole words,
then the bytes that are left. What a copying loop leaves is one
definition again, `copy`: the state in which the `n` places from one
address on hold the `n` bytes that lay from another address on. The
theorem `memcpy_bytes`: with `n` in `a2`, the machine comes to the
return address in the state

    copy (a0) (a1) n, with t0, t1 and a1 to a7 changed

Assumed: the two areas do not overlap; the one that is written lies
apart from the code and ends below the top of the address space; and
the areas are shorter than sixteen bytes or lie alike in a word (their
addresses leave the same remainder when divided by four).

The last assumption is a limit of this proof, not of the code. When
the addresses do not lie alike, the code takes another way: it reads
whole words where the source has them and puts each word that it
stores together from two of them with shifts, and it uses a frame of
16 bytes on the stack for the first and the last of them. 75 of the 123
instructions are on that way only, and the theorem says nothing about
them. In the kernel the copies are of whole structures at addresses
that four divides; a proof of a caller has to show that for its call.

As with `memset`, fewer than sixteen bytes that end exactly at the top
of the address space are not copied (`nothing_at_the_top`).

The machine got four forms of instruction to read these bytes: `lh`,
`sh`, and the shifts by a register, `sll` and `srl`. All four occur
only on the way that is not proven; they are decoded and compared with
the disassembler, and the two shifts are tied to the official model.

Three axioms, six seconds, about 290 lines.

### A call that returns, in a function outside the core

`dertos_kernel::started` gives the registers with which a task starts
(REQ-TSK-001). It is not part of the proven core, so no model by Aeneas
exists for it. In the image the compiler has put two more functions
into it: the board's `start`, which contains unsafe code (it makes a
slice of the task's stack from an address), and the architecture's
`Context::new`. The result is 62 instructions at `0x8000426a`, with a
search through the table of regions and a call to `memset`.

What it has to do is written in Lean after the source
(`lean/MC/Proof/KernelStarted.lean`, `start`): the task is one of the
table, the region of its stack is one of the regions, that region does
not begin at zero, four divides its first address, it does not go
beyond the last address, sixteen divides its end, and the task has a
region of code; then the task starts with its stack pointer at that end
and its program counter at the first address of its code.

The theorem `started_bytes`: from the first instruction the machine
comes to the return address, and at the address that `a0` held there
is what `start` says: a zero for nothing, or a one, a return address of
zero, the stack pointer, 29 registers of zero and the program counter.
Every register that a function keeps is as it was, and so is memory but
for the result and the 16 bytes of the function's frame.

- **The call.** The walk reaches the first address of `memset` with
  the return address in `ra`. There the proof does not walk on: the
  theorem `memset_bytes` gives the state at the return address, with
  116 bytes filled and five registers changed. From that state the
  walk goes on through the rest of `started`: three stores, the exit,
  and the loads of the saved registers, which are read through the
  stores and through the filled area. The side conditions of the
  theorem (the code is loaded, the area ends below the top of the
  address space and lies apart from the code) are five short lines.
- **The search.** The loop over the regions runs as often as a
  register says. One lemma says what once round does, with four ways
  through it; an induction over the number of regions gives the loop:
  it ends at the first region that is the task's code, or after the
  last.
- **Eight ways through the code.** Seven return nothing, one for each
  thing that can be wrong. Each is a walk to the end and one closing
  tactic.

Three axioms, 46 seconds, about 470 lines, of which a third say what
the function has to do or are lemmas about arithmetic.

A statement written by hand can be wrong, and nothing but the bytes
checks it here. How far they do was measured as for the layout
(`tools/statements.py`): fifteen wrong statements, each with one thing
changed in every place of the file where it is written.

| Wrong in the statement | Rejected |
|---|---|
| the stack's region is named at byte 36 -> 32 | yes |
| an entry of the table of tasks has 48 bytes -> 40 | yes |
| an entry of the table of regions has 20 bytes -> 24 | yes |
| what the owner may do is in byte 17 -> 16 | yes |
| code is marked 2 -> 1 | yes |
| sixteen divides the end of the stack -> thirty-two | yes |
| the size is rounded down to 4 -> to 8 | yes |
| the task is one of 2 -> one of 3 | yes |
| the program counter is the region's word 8 -> 12 | yes |
| 29 registers of zero (116 bytes) -> 30 (120) | yes |
| the program counter is returned at byte 128 -> 124 | yes |
| the stack pointer is returned at byte 8 -> 4, the zero at 4 -> 8 | yes |
| a result is marked 1 -> 2 | yes |
| no result is marked 0 -> 1 | yes |
| memory is as it was but for 132 bytes of the result -> 128 | yes |

All fifteen are rejected. That says that the theorem depends on each
of these numbers. It does not say that the statement is what was meant:
a statement that agrees with the bytes and with a misreading of the
source would pass. Reading it against the source stays a person's work.

### A function with a frame, which calls three others

The kernel keeps what it must not lose twice, the second time with every
bit inverted, and reads it only through `Twice::get`, which compares the
two (REQ-KRN-004). In the source that is one line. In the image, for the
registers of a task, it is 50 instructions at `0x8000439c` with a frame
of 272 bytes: a loop inverts 31 words of the first copy into the frame,
`memcpy` moves them to another place in the frame, the last word is
compared on its own, `memcmp` compares the rest with the second copy, and
`memcpy` writes the value to where the result goes. The move inside the
frame does nothing for the result; 124 of the 272 bytes are there for it.

What it has to do is three lines (`lean/MC/Proof/KernelGet.lean`,
`Fits`): the two copies fit if each of the 128 bytes of the second is
the byte of the first, inverted. The theorem `get_bytes`: from the first
instruction the machine comes to the return address, and at the address
that `a0` held there is a one and the 128 bytes of the value, if the
copies fit, and a zero if they do not. Every register that a function
keeps is as it was, and so is memory but for the result and the 272
bytes below the stack pointer.

- **Two halves, joined by what is known.** The first half ends when the
  first call has returned; the second begins there. The first does not
  give the second a state written out, as the loops do, but a state of
  which some things are known: where the machine is, the registers,
  four words of the frame, the bytes of the inverted copy, and that the
  rest of memory is as it was. That is how every proof here begins, at its entry. Each half is
  then a proof of its own, and the theorem about the whole is some
  forty lines that carry the facts from the one to the other.
- **A frame as a statement.** "Memory is as it was but for 272 bytes
  below the stack pointer" is what a caller needs of a function with a
  frame: its own frame lies above and is not touched. On the ways that
  `get` takes through `memcpy` that function stores nothing in its own
  frame, so nothing is written below the 272 bytes either.
- **What the loop leaves.** The loop stores words that it computes, so
  neither `fill` nor `copy` says what it leaves. A third notion does,
  of which those two are cases: `patch`, the state in which an area
  holds what a function says of each place.
- **Three calls.** Each is one application of the theorem about the
  callee. For `memcmp` that theorem gives a value, and a lemma about it
  turns "the value is zero" into "the bytes are equal".

Assumed: the frame, the result and the value lie apart from each other;
the frame and the result lie apart from the code; the frame is in the
address space and the result ends below its top; and the result and the
value lie alike in a word, which `memcpy` is proven for.

Three axioms, 15 seconds, about 480 lines. Twelve wrong statements were
tried as for `started`:

| Wrong in the statement | Rejected |
|---|---|
| the second copy lies 128 bytes after the first -> 124 | yes |
| a copy has 128 bytes -> 124 | yes |
| a copy has 128 bytes -> 132 | yes |
| the second copy is the first with every bit inverted -> the first | yes |
| a value is marked 1 -> 2 | yes |
| no value is marked 0 -> 1 | yes |
| the value is returned from byte 4 on -> from byte 8 on | yes |
| 128 bytes are returned -> 132 | yes |
| what is returned is the first copy -> the second | yes |
| memory is as it was but for 132 bytes of the result -> 128 | yes |
| memory is as it was but for a frame of 272 bytes -> 256 | yes |
| the machine returns to the address in ra -> in t0 | yes |

### A call of a function with a frame, and an end that does not return

`Kernel::saved` gives the registers of a task as they were last kept. In
the image it is 36 instructions at `0x80004338` with a frame of 144
bytes: it finds the place of the task's registers in the kernel's state,
calls `get` with room for the answer in its own frame, and then either
copies the registers to its caller with `memcpy`, or, if `get` found that
the two copies do not fit, calls the board's `halt` with the reason
"state corrupt". That call does not come back.

The theorem `saved_bytes` (`lean/MC/Proof/KernelSaved.lean`) has three
ends. For a task that does not exist the machine is back at the caller
with a zero. For a task whose copies fit it is back with a one and the
128 bytes of its registers. For one whose copies do not fit it is at the
first instruction of `halt`, with a four in `a2` and the board in `a0`
and `a1`; what `halt` does from there is not part of this theorem.
Memory is as it was but for the result and 416 bytes below the stack
pointer, the two frames.

- **The call.** The walk stops at the first address of `get`, and one
  application of `get_bytes` gives what is known at the return address.
  Its eleven assumptions about where things lie are a line each, from
  the assumptions of `saved`: the frame of `get` is the 272 bytes below
  the frame of `saved`, and its result lies in that frame.
- **After the call.** `saved` has stored three registers in its frame
  before the call and reads them back at the end. The theorem about
  `get` says that memory is as it was but for 272 bytes below its stack
  pointer and its result; the three words lie above both, so they are
  what was stored. That is the whole of what a caller needs of a callee
  with a frame, and it was enough.
- **An end at another function.** "The machine comes to `halt` with
  these registers" is a statement like "it comes to the return address";
  nothing new was needed for it.

Three axioms, 19 seconds, about 270 lines. Nine wrong statements were
tried:

| Wrong in the statement | Rejected |
|---|---|
| the registers are kept from 0x80100138 on -> from 0x80100038 on | yes |
| the two copies of a task's registers take 256 bytes -> 128 | yes |
| there are two tasks -> three | yes |
| no task is marked 0 -> 1 | yes |
| the registers are returned from byte 4 on -> from byte 0 on | yes |
| the reason for the halt is 4 -> 3 | yes |
| the board is the word at 0x80100090 -> at 0x80100094 | yes |
| `halt` is at 0x80006488 -> the machine returns to the caller | yes |
| memory is as it was but for 416 bytes of stack -> 144, the frame of `saved` alone | yes |

### The kernel's entry as Lean data, and its loops from a tool

`dertos_trap` is what runs at every entry into the kernel: 5972 bytes at
`0x80004a90`, 2081 instructions, with the proven core's step and its
choice of the next task inlined. It has 31 loops of 4 to 89
instructions. Nothing here proves what it does. This step is about the
part that the sections above did by hand: finding the loops, and saying
something of each that a walk can go on from.

**The bytes.** `tools/image.py` writes a function of this size as pieces
of about 256 bytes, cut where an instruction begins: 24 pieces here, and
a file of lemmas for each. The code is the pieces one after another, so
that a piece is loaded follows from the whole being loaded, and the
lemmas still speak of the whole function. 2068 instructions have their
two lemmas, and `tools/compare.py` finds the decoder and the
disassembler agree on all of them. The other 13 are instructions that
the machine does not have: six writes to the registers of the memory
protection, four `ebreak` with which the board prints, three `c.nop`. A
walk stops in front of them.

**The tool.** `tools/loops.py` reads the loops from the image, and for
each one that has no instruction that the machine lacks, and calls no
function but one that has a theorem of the same form, it writes a
theorem and its proof. The statement has one form:

> If the function is loaded and the machine is at the loop, it comes to
> the place after the loop, or to one of several if the loop leaves to
> several, in the state in which it began but for these registers, which
> hold some value; and, if the loop stores, but for these bytes, which
> hold some value.

So the loop ends, and every register and every byte of memory that the
theorem does not name is as it was. What the named ones hold is not
said: this is the frame of a loop's statement and not what the loop
computes. That has to be said by a person, or come from the proofs of
the source.

The proof is tried in three forms, each if the one before is not there
or Lean refuses it:

- **Counted.** The only way out of the loop is its back branch
  `bne r, s`; `r` is moved once a round by a constant, and `s` is not
  written. The theorem assumes that `s` is `k + 1` steps ahead of `r`
  (`Steps` in `lean/MC/Rv32.lean`) and is an induction over `k`. The
  tool writes the induction; the walk through the body splits at every
  branch that the facts do not decide and goes both ways. The sum may
  also be made in a second register and copied back.

  A loop of this form may store, if every store goes through one
  register that the loop moves by a constant once a round, after the
  stores, and into the bytes of that one step. The theorem then names
  the bytes of `k + 1` such steps from where that register points, and
  assumes that the code is none of them. A store may be on some ways
  through the round only. Four loops of the entry are of this kind.
  They are one loop of the source, compiled four times: the one that
  writes the second, inverted copy of what the kernel keeps twice.
- **Unrolled.** The theorem begins at the straight code before the loop,
  and the walk goes round as often as the constants there make it. Most
  of these are loops over the two tasks that end on a flag, which is
  zero before the first round and one after it. Two things such a
  loop may do:

  *Leave to several places.* The theorem says that the machine comes to
  one of them. A way out that is a jump to where several ways meet is
  followed to there.

  *Store.* The tool follows every register through the copies and the
  constants added to it, back to a register of the state in which the
  theorem begins. For each such register it names the bytes from the
  first to the last that a store through it can reach, and the theorem
  assumes that the code is none of them. The straight code before the
  loop may store too, and then the theorem begins further back: the
  loop at `0x80005e7e` runs up to a 2 that is set fifteen instructions
  before it, with nine stores into the frame between. The tool goes
  round the loop with the machine as long as constants decide its
  branches, so it sees that a loop which goes round twice on a flag
  stores through one register the first time and another the second.

  *Call.* Three loops of the entry call functions: `memcpy`;
  `Twice::get`; and `Kept::new` with `memcpy` behind it. Each of these
  functions has a theorem in the loops' own form
  (`lean/MC/Proof/KernelCalls.lean`): from its first instruction the
  machine comes to the return address, in the state in which it began
  but for these registers and these bytes. The walk stops where the
  function begins and goes on behind it by that theorem, and the
  registers and bytes of the function are among those of the loop. What
  the function's theorem assumes, the loop's theorem assumes of the
  registers at its own start, for every time that the function is
  called: that the function's code is loaded and is none of the bytes
  left open, and what the function needs of its arguments. Where that
  is arithmetic, nothing is assumed. `Twice::get` needs its frame of
  272 bytes below the stack pointer apart from its result, which the
  loop puts at byte 216 above the stack pointer: that holds wherever
  the stack is. That the result is apart from the table that the
  function reads is assumed, because the table is at an address in
  another register. Before the tool uses a function's theorem it
  compares the bytes of the program at that address with the bytes that
  the theorem is about.
- **By rounds.** A walk that goes round goes every way through the
  second round once for every way through the first. The loop at
  `0x8000578c` has twenty ways through a round, so four hundred through
  two, and the walk did not end in the time it has. Here every round
  has a theorem of its own. It walks one round from the head of the
  loop, and where it comes to the head again it goes on by the theorem
  of the next round. What tells the rounds apart is what the tool knows
  of the registers at the head: those that hold one constant on every
  way there, such as a flag that is 1 in the first round and 0 in the
  second. Each round's theorem assumes its constants, and the walk
  before it shows them. Two loops of the entry are proven so, each in
  two rounds: the one above, and the largest, 89 instructions at
  `0x80004cb0`, which reads what the kernel keeps of each task and
  leaves on twelve ways, eleven of them jumps to one place.

A loop that is counted or unrolled may have a loop inside that has a
theorem already. The walk stops at the inner loop and goes on behind it
by that theorem. If the inner loop counts, the outer theorem assumes
what the inner one assumes, said of the registers at its own start, and
only for the case that the branches in front of the inner loop lead to
it. For the one such loop of the entry the tool states what a person had
written a step before: if `s2` is not zero, `a2` is `k + 1` steps of
eight ahead of `a6`. Where the outer loop is counted, that has to be
said of registers which the outer loop leaves alone, so that it holds in
every round.

| Of the 31 loops | |
|---|---|
| a theorem, counted (steps of 1, 4, 8, 12 and 80), of a loop that stores nothing | 12 |
| a theorem, counted, of a loop that stores | 4 |
| a theorem, unrolled, of a loop that calls nothing (one of them stores and leaves to two places, one has a loop inside) | 9 |
| a theorem, unrolled, of a loop that calls (all three store, one leaves to two places) | 3 |
| a theorem, by rounds (both store, one leaves to two places) | 2 |
| nothing stated: it has an instruction that the machine does not have | 1 |

Lean also accepts a statement that says nothing, so for each theorem the
tool states the same with something left out. For 29 of the 30 that is a
register which the loop writes on every way through it; for the other
the tool finds no such register. For each of the ten that store it
is bytes: those of one round, or the last byte of an area. For each of
the three that leave to two places it is one place, for the one with a
loop inside what it assumes of that loop's count, and for each of the
three that call the first thing that it assumes for a function. Lean
refuses all 46. The 30 theorems rest on the three axioms. Nobody wrote
an address, a register or a line of proof for them:
`lean/MC/Proof/KernelTrapLoops.lean`, about 590 lines, is the tool's.
What a person wrote for the three loops that call is the theorem of each
function, and an entry in a table of the tool that says of each theorem
which registers it speaks of, what it leaves open and what it assumes.

Writing the data takes two and a quarter minutes, and the tool ten
minutes with six proofs tried at once. Most of that is the two loops
that are proven by rounds: the unrolled form is tried for them first,
and fails only when its time is up. Checking the 24 files of lemmas and
the theorems again is part of `check.sh`.

**A second build.** Every build gives other machine code, so the tool
was run as it is on the kernel of another system, `ipc`: there the
entry is 5884 bytes at `0x80004b50` with 27 loops. That system has five
tasks where `check` has two, and the compiler made other loops of the
same source: a loop over the tasks that ends on a flag in `check` counts
up to a bound in `ipc`.

The first run there gave 20 theorems, and no theorem for three loops
that the forms above were meant to cover. Two of them needed little: a
counted loop whose stores are on some ways through the round only, and
a counted loop with a loop inside. Both are in the tool now, and 22 of
the 27 have a theorem (20 counted, five of those of loops that store and
one with a loop inside, and two unrolled), with 30 of 30 wrong
statements refused. The third is open. It is the largest loop, 86
instructions; it counts in one register and stores through the sum of
that register and another, and the tool follows a register through
copies and constants only. The other four without a theorem call a
function (three) or print (one).

The step with calls left that count as it was: the functions lie at
other addresses in that kernel, and the tool found none of the theorems
to be about their bytes. Since the theorems of the functions were moved
to that kernel (the section "Proofs moved to another build"), two of the
three have a theorem, the loop of `Twice::get` among them: 24 of 27,
with 36 of 36 wrong statements refused
(`lean/MC/Proof/IpcTrapLoops.lean`). For the third, the loop of
`Kept::new` that goes round five times, Lean accepted none of the tool's
proofs in its time. The tool used to tell apart the first four times
round a loop and no more; it now follows the machine eight times round,
which a loop over five tasks needs. In `check` its file is the same as
before.

So the forms are not fitted to one image, but they were found on one,
and a build with other tables showed at once what was missing.

The tool needs a disassembler for RISC-V, which the container of the
checks does not have. So the wrong statements are tried where the tool
runs; what every run of `check.sh` checks is the 30 theorems.

What this is not:

- **It is not a proof about the entry.** A walk uses seven of the
  theorems (the next section); it covers 325 of the 2081 instructions.
  Whoever uses a counted one has to show its assumption, that the bound
  is a whole number of steps ahead.
- **One of the 30 says less than it seems to.** The loop at `0x80004bac`
  reads the two halves of the machine's time until two readings of the
  upper half agree. In this machine memory changes only when the code
  stores, so the loop leaves in its first round. The theorem is true of
  the bytes on this machine and says nothing about a timer that counts.
- **One loop has nothing.** It prints with `ebreak`, which the machine
  does not have.
- **A loop that calls is proven with the functions of its build.** A
  function's theorem is about its bytes at its address in one kernel.
  In another build the function lies elsewhere and may be other code;
  the tool then finds no theorem for it until one is moved there (the
  section "Proofs moved to another build"). And a
  loop's theorem carries what the function's theorem lacks: `memcpy` is
  proven for two areas that lie alike in a word, so the loop that copies
  into the kernel's state assumes that of the stack pointer.
- **Of a loop that stores, the theorem says where, and not what.** What
  is in those bytes afterwards is what the loop is for. And where is an
  upper bound: for a loop that is not counted, the bytes named are all
  from the first to the last that a store through one register can
  reach, in any round, whether or not a store goes to each.
- **The rounds are told apart by constants only.** A loop whose rounds
  differ in something that the tool cannot say of a register, a value
  that was loaded or computed, has no theorem by rounds. No loop of the
  entry needed more.

### A walk behind the loops

`lean/MC/Proof/KernelTrapWalk.lean` is the first proof that uses the
tool's theorems, and it is written by hand. It walks through 124
instructions of the entry, from `0x80004e26` to `0x80004f72`. Read
against the source, that piece is the check of the kernel's state at
every entry (`consistent` of the proven core, ADR 0010) and the search
for the task to run: three passes over the table of tasks, one of them
with a pass over the channels inside. That reading is no part of the
theorem, which says:

> If the function is loaded, the machine is at `0x80004e26`, `s2` is
> less than 2 ^ 29, and the code is none of the 52 bytes from byte 12
> of the frame on, then the machine comes to `0x80004f72`, or to
> `0x80005016` where the kernel halts; in the state in which it began
> but for those 52 bytes and for the registers `t0`, `s0`, `s1` and
> `a0` to `a7`.

The piece has five loops, and each has a theorem of the tool; one of
them has another inside. The proof of the walk is twenty lines, and Lean
checks the file in seven seconds.

What a theorem of the tool costs to use:

- **Unrolled:** nothing. It begins where the walk stands.
- **Counted, with a count in the code:** one line. The loop over the two
  tasks runs from byte 288 of the frame to byte 448 in steps of 80;
  that these are two steps is arithmetic on constants.
- **Counted, with a count in the data:** a fact about the data. The
  inner loop runs over a table whose length is in `s2`, in steps of
  eight bytes. The theorem needs `s2` below 2 ^ 29, so that eight times
  it is still a word, and a lemma of three lines for that case. With
  more entries the loop would still end, but not after that many rounds.
  No table of a system is that long; the walk takes the bound as an
  assumption, and nothing here gets it from the description of a system.

A walk splits at every branch that the facts do not decide, and the ways
are then at different places. A new tactic, `ways_at`, takes those that
stand at one address: there the next theorem is applied, and the walk
goes on. Because nothing is known of what a loop leaves in its
registers, every branch on such a register splits; the statement
gathers the ways again, as one state with some values and one of two
places. The walk ends on four ways.

Four wrong statements of the walk are refused (`tools/statements.py
walk`): a register that the walk writes said to be as it was, four
bytes fewer, the bytes begun four later, and one place to come out at
in place of two. The theorem about the loop with a loop inside was
written by hand at first. A wrong statement of it was accepted then, and
rightly: it had assumed that its flag is clear when the loop is met, and
holds without that. The tool's theorem does not assume it.

**A longer walk, with calls.** A second theorem of the file, `entered`,
begins further up, at `0x80004bba`, and goes on by the first where that
begins:

> If the entry, `memcpy` and `Kernel::read` are loaded and are none of
> the bytes of five areas; the machine is at `0x80004bba`; the 1104
> bytes from the stack pointer on do not run past the end of the memory;
> the stack pointer and the address in `a1` are multiples of four; the
> 96 bytes at that address are none of the 96 bytes from byte 928 of
> the frame on; and `s2` is less than 2 ^ 29: then the machine comes to
> `0x80004f72`, or to one of four places where the kernel gives up; in
> the state in which it began but for 23 registers and the five areas,
> which are 72 and 317 bytes of the frame, the 96 bytes from byte 928
> on, 40 bytes from byte 112 behind the address in `s1`, and 52 from
> byte 24 behind the address in `s4`.

That is 325 instructions of the entry with seven loops, and four calls
on the way. One call, of `memcpy`, is in a loop that goes round twice;
the walk passes that loop by the tool's theorem. Three stand between the
loops: `memcpy` twice, and `Kernel::read`, which is given two words and
their mirror and returns after six instructions if they fit, and calls
the board's `halt` if not.
The walk goes on behind each by the function's theorem. For
`Kernel::read` that gives two places, the return address and the place
in the function from where it halts, and the second is one of the four
places where the walk ends.

What a call costs to pass: for `memcpy`, that its area does not wrap
round the end of the memory, and that the two areas lie apart and lie
alike in a word. From the frame into the frame both are arithmetic, once
the frame is assumed not to wrap. For the copy from the address in `a1`
they are assumptions of the theorem, because the walk knows nothing of
`a1`: it begins in the middle of the function.

The proof is forty lines, and Lean checks the file in half a minute.
Five wrong statements of it are refused as well: a register said to be
as it was, one byte fewer of the frame, the place in `Kernel::read` left
out, a frame of 1024 bytes that does not wrap in place of 1104, and an
address in `a1` that is a multiple of two only.

A sixth, with four bytes fewer at the address in `s1`, is not among
them. Lean had not decided it when its fifteen minutes were up, and the
tool counted that as a refusal. It is none: a check that does not end
has said nothing. The tools that try wrong statements now tell the two
apart, a wrong statement counts only when Lean has ended and said no,
and the counts of refused statements here were all taken again that
way. Where the time went is under "Found on the way".

What this is not: the walk does not say what the piece computes, so not
that the kernel halts exactly when its state is not consistent. It
begins in the middle of the function, with nothing known of the
registers, and it ends before the next call. In front of it are two
calls of functions that have no theorem a walk can pass (`mirror`, which
is not proven, and `memcmp`), and the loop that reads the time. The walk
begins behind that loop and not in front of it for a reason that is a
limit of the loops' theorems: the theorem of that loop begins with the
straight code before it, which also puts two addresses of the frame into
`s4` and `s5`, and of a register that it writes a theorem says only that
it holds some value. The walk needs those addresses later. Behind the
walk the next call is of `images_intact`, which is proven, but not in
the form that a walk passes.

### A spike in the other direction: code that comes with its proof

Everything above proves something about bytes that a compiler made. The
proofs are per image and largely by hand, and that does not scale: the
functional proofs cover about a tenth of the kernel's entry. `lean/MC/Gen/`
tries the other direction. The code is made from the model that Aeneas
gives of a function, in a form about which the proof is routine, and
nothing that makes it is trusted: Lean checks the result.

Two layers. The first is proven once:

- `Gen/Returns.lean`: `Returns m p`, "if the model `m` returns a value, `p`
  holds of it", with a rule for loops that needs no measure of progress.
- `Gen/Asm.lean`: programs made of instructions (with loads and stores of
  a word), sequence, choice and loop (`Stmt`), what they mean as a function
  on states (`denote`), and their translation to instructions (`compile`). `compile_correct`: where the
  instructions are in memory and `denote` returns a state, the machine
  comes to that state behind the last of them.
- `Gen/Model.lean`: what each checked operation of a model says of the
  word that it returns, the tactic `follow`, and `loop_follows` for a
  loop of a model and a loop of a program that go round together.
- `Gen/Bytes.lean`: an encoder that proposes bytes. It is not trusted:
  the proof asks the machine's decoder what the bytes are.

The second is per function. Two functions of the core have it:

- `Gen/Checksum.lean`, `checksum::with`: one loop, no memory.
  `checksum_bytes`: where the 68 bytes are in memory and the machine is at
  the first with `sum` in `a0` and `byte` in `a1`, if the model returns a
  value the machine comes to the address in `ra` with that value in `a0`,
  and has changed no memory and no register but `a0` and five temporary
  ones.
- `Gen/Set.lean`, `kernel::set`: reads and writes a table of tasks and
  writes an effect, laid out as the compiler lays them out for the rest of
  the kernel (`MC.Layout`). `set_bytes` has the conclusion of `set_agrees`
  above, for 84 bytes of our own: the table and the effect that the model
  returns are in memory, nothing else has changed. A program names the
  areas that it may write, a store outside them is a failure of its
  meaning, and `compile_correct` wants the code outside them.

Both rest on three axioms and take four and nine seconds to check.

| | rustc | here |
|---|---|---|
| `checksum::with` | 14 instructions, 38 bytes | 17 instructions, 68 bytes |
| `kernel::set` | 36 instructions, 94 bytes | 21 instructions, 84 bytes |

The code here uses no compressed instructions. `kernel::set` is shorter
because it has no path for a failure: the theorem is about the case in
which the model returns a value, and that it does is what the proofs of
the core show.

What the spike shows:

- Lean checks everything; the encoder, and whatever writes a program and
  its proof, need no trust. The theorem is about bytes at any address, so
  it does not change with the image or with the compiler's version, which
  the proofs above do.
- For a function that only computes, the proof has no idea of its own:
  the program, which register holds which variable of the model each time
  round a loop, and a fixed sequence of tactics (`follow`, `loop_follows`).

What it does not show, and what stopped it:

- **Nothing writes the programs and proofs yet.** Both are by hand here.
  For `checksum::with` what is left is ordinary compiler work. No
  generator was built.
- **Data in memory needed a proof by hand.** `Gen/Set.lean` is 267 lines,
  about as many as the proof about rustc's bytes (`Proof/KernelSet.lean`,
  258). Following the model and running the program are routine; that the
  table in memory is the model's table after the stores is argued case by
  case, with lemmas about one type's layout that were written by hand
  before. To make that routine, the lemmas about how a type lies in memory
  and how a store to a field changes it would have to be generated for
  every type. That is the open piece, and the condition for going on was
  that no function needs a proof of its own.
- The table has two tasks, as in the proofs above.
- No calls, no stack, no second processor.
- Code made this way has to be linked into a system whose other code a
  compiler made, with its conventions. Not tried.
- The theorem says nothing if the model fails or does not end.
- What stays trusted: Lean's kernel, the statement, the processor model,
  how the bytes get into the chip, the chip, and all code not made this
  way.

### What the compiler's own account says at the loops: a count

The proofs above were written for each function. A method that is to run
at every build has to get what a person supplied from somewhere else: which
loop of the source a loop of the machine is, and where each variable of the
source is. The compiler writes both down for a debugger. Nobody had counted
how much of it is there in an optimised Rust build, so `tools/hints.py`
counts it; nothing it reads would be believed, each claim would be a hint
for a proof to check. For every loop that `tools/outline.py` finds in a
function it asks the debug information:

1. Which loop of the source is it? The line table gives each instruction
   its place in the source through every inlined function; the loop of the
   source is the innermost one that contains nearly all instructions of
   the machine's loop. An instruction without a line counts for neither.
2. Is it the only loop of the machine for that loop of the source, in that
   inlined copy?
3. Where, at the first instruction of the loop, is every variable that the
   loop of the source names and that exists before it (the arguments of
   the loop function that Aeneas makes, which keeps their names)?

For the kernel's entry of the system `check` (`dertos_trap`, 2081
instructions, the core inlined into it; Rust 1.100.0, the settings of
every system):

| | |
|---|---|
| Loops of the machine | 31 |
| with one loop of the source in the proven core | 19 |
| with one loop of the source in the shell | 4 |
| with none: copies and comparisons of the library, called by the shell | 8 |
| Loops of the source with more than one loop of the machine | 0 |
| Variables that the 19 loops of the core need | 79 |
| found at the first instruction | 36 |
| Loops of the core with every variable found | 1 |

By what the loop does with a variable, in the core: of 19 counters 5 are
found, of 20 results (a flag, the best so far) 8, of 40 that are only read
23. A variable that is found is in a register (23), in memory (6), in
pieces (7) or a constant (2). Of those not found nearly all have no entry
at all in that copy of the function; three are described at some other
instruction of the loop. Of the 14 counters not found, 10 are in a loop
with a register that one instruction moves by a constant. 131 of the 593
instructions in loops have no line.

So the two halves differ. The structure is all there: every loop of the
core is tied to its loop of the source and to its inlined copy, one to
one, and that is what the tools that search for such a correspondence
fail on. The values are not: the counter and the result, which are what a
statement about a loop is about, are what the optimiser rewrites and then
no longer describes. Hints alone leave one loop in nineteen with nothing
to search for. What is left to find is small and of one form, a relation
between a named value of the model and a register at a known place, but
it has to be found.

Other functions of the same image: `images_intact` 1 loop of the core, 2
of 2 variables; `kernel::fault` 1 loop, 3 of 3; `dertos_init` 3 loops, 4
of 13.

Two more things were looked at:

- **The layout of the data.** For `Task`, `TaskState`, `OnFault` and
  `Effect` the debug information gives the size, the place of every field,
  the place and width of the tag and the number of every case. All of it
  agrees with `lean/MC/Proof/Layout.lean`, which was read off the machine
  code by hand and is known to be right because the proofs check.
- **Debug information changes the code.** The same build without it
  (`CARGO_PROFILE_RELEASE_DEBUG=false`) gives a `dertos_trap` of 5956
  bytes instead of 5972, and other names for the crates. The systems are
  built with it, so the hints are about the code that runs; but "the
  debug information is only a description" is not true of this compiler.

`python3 tools/hints.py <program> <symbol> [table.md]` repeats the count;
it needs `llvm-dwarfdump` and `llvm-symbolizer` (Homebrew's LLVM).

### How much is left to search for

If the debug information does not place a counter or a result, how large
is the search for it? Three cheap sources were tried on the same loops,
each again only a source of candidates.

**The calling function.** A parameter that has no entry in an inlined
copy is often a variable of the caller that has one. Following the call
in the source places 13 of the 17 lost variables that a loop only reads
(`tasks`, `now`, `channels`), and none of the others.

**The registers that the loop carries** (`tools/carried.py`). From the
instructions alone: a register is carried if the loop writes it and its
value at the first instruction can still be read. The 19 loops of the
core carry two to five registers each. Fourteen of them have a counter or
a result to place, one to three variables. In thirteen there are 2 to 20
ways to give each lost variable a carried register of its own, 90 ways
in all; in one (`idle.rs:47`) the loop carries two registers and three
variables are lost, so one of them is not in a register there.

**A run.** The system runs in the emulator with the registers written
down at the first instruction of every loop; a carried register that
moves by the same amount in every round counts. Where one instruction of
a loop moves a register by a constant and the run decides, the run
agrees: 5 of 5 here, and 11 to 13 of as many in the kernels of nine other
systems. But the run decides little. Of the 14 loops, 8 never go twice
round in the scenario, and in 4 the result does not change while the
scenario runs; 2 are settled by it. The scenarios were written to show
behaviour, not to turn every loop.

| Loops of the core, system `check` | |
|---|---|
| All | 19 |
| Nothing lost but values that are only read | 5 |
| A counter or a result to place | 14 |
| of them with 2 to 20 ways to place them among carried registers | 13 |
| of them with fewer carried registers than lost variables | 1 |
| of them settled by the run of the scenario | 2 |

The kernels of nine other systems (15 loops of the core each) give the
same picture: 14 loops with something to place, 13 of them with 1 to 12
ways, 63 in all.

What this says: the search that the debug information leaves is a few
dozen candidates for a whole kernel entry, found without running
anything; so it is small enough to hand every candidate to a checker and
keep the one that proves. What it does not say: that one of the
candidates proves. A carried register may hold a value in another form
than the model does (an address that moves by the size of an entry where
the model counts entries; a flag turned round), and no proof was tried
here. That, and not the search, is the open question now.

`python3 tools/carried.py <program> <symbol> <table.json> <images>
<system> [table.md]` repeats it; `table.json` is written by `hints.py`
beside its table, and the emulator is `qemu-system-riscv32`.

### Loops found by trying, in two builds

The question that the two counts left: does one of the candidates prove,
without text written for that loop, and again when the compiler has made
other code?

`lean/MC/Find/Loop.lean` has what is proven once. `loop_leads` ties a loop
of the machine to a loop of a model: if in every round of the model the
machine goes from a state that a relation `R` ties to the model's values
to a state that `R` ties to the next ones, or that `Q` ties to the result,
then where the model's loop returns a value the machine arrives in a state
that `Q` ties to it. What is left for one loop is one round. Beside it are
a few facts about steps, bits and the model's numbers, none about a
function.

`tools/find.py` puts a description of each loop together, from three
places and with nothing typed in:

- from the file that Aeneas made, by the name of the function that the
  debug information gives for the loop: the model's loop, its values, the
  fields that it reads of an entry, and the functions of the model that
  it calls;
- from the instructions: where the loop begins and leaves, how it goes
  round, the registers that it carries and those that it only reads, the
  numbers that the code before the loop puts into such a register, and a
  register that it adds to others to make an address (where the table
  begins);
- from the debug information: the size of an entry and the places of its
  fields; for a field with cases (the state of a task), which number in
  memory is which case and where each case keeps what it carries; and
  from what the loop loads, where the register points inside an entry.

What is open is which carried registers hold the model's value and which
one moves, and which registers hold the values that the model only reads;
for a value that is there or not and that the model only reads, also
whether the code is made for the case that it is not there; for a value
that is a record, which of its fields is in which register, is equal to
a value that the model only reads, or is not kept at all.
The tool writes every way out as a Lean file from one template, the
statement and one proof script for all, and keeps the file that Lean
accepts.

The template covers four things that the compiler does:

- **How the loop goes round.** A register moves through the entries up to
  another register; or, for a table of two entries, the loop is unrolled
  around a register that is zero in the first round, and the address of
  the second entry waits in another register.
- **How a value is held.** A number, a set of bits or a yes-or-no in one
  register; a number of 64 bits in two; a number that is there or not in
  two, of 64 bits in three; a record that is there or not in a register
  that says whether and one for each field that the code keeps.
- **What an entry is.** Fields that are numbers, of a byte or of words,
  and one field with cases, laid out as the debug information says, cases
  inside cases included (a task that receives, with a time limit or
  without).
- **What the model does in a round.** It may call functions of the model
  that only decide, and read the table a second time at a place that its
  value names; the code does that by an address that it computes from
  where the table begins. It may read a second table, of up to eight
  entries, at a place that an entry of the first names. And it may run a
  loop of the model: then the proof goes to the first instruction of the
  machine's loop for that one, uses the theorem that the tool found for
  it, and goes on from the state behind it, which is the state before
  with the registers written that the inner theorem names.

For the kernel of the system `check` (two tasks), and for the kernel of
the system `ipc`, where the same loops of the source are at other
addresses, in other registers, and two of them in the other form:

| Of the source | `check`: loop | ways | proven | refused | `ipc`: loop | ways | proven | refused |
|---|---|---|---|---|---|---|---|---|
| `idle::bound`: the least depth that a waiting task allows | 0x800058de | 2 | 1 | 1 | 0x800058d2 | 2 | 1 | 1 |
| the same, a second time in the code | 0x80005972 | 2 | 1 | 1 | 0x800059b2 | 2 | 1 | 1 |
| `kernel::attentive`: no waiting task has a notification | 0x80004ef8 | 2 | 1 | 1 | 0x80004fb8 | 2 | 1 | 1 |
| `kernel::permitted`: a channel between two tasks | 0x80004ec6 | 4 | 1 | 3 | 0x80004f8e | 4 | 1 | 3 |
| the same, a second time | 0x80005586 | 4 | 1 | 3 | 0x8000560a | 4 | 1 | 3 |
| `kernel::allowed`: a signal lets a task set notifications | 0x80005516 | 12 | 1 | 11 | 0x80005592 | 12 | 1 | 11 |
| `kernel::settled`: no task's time to wake is past (unrolled in `check`) | 0x80004e2e | 6 | 1 | 5 | 0x80004ee8 | 24 | 1 | 23 |
| `timer::next_deadline`: the earliest time that a task waits for (unrolled in `check`) | 0x80005832 | 6 | 1 | 5 | 0x8000581c | 24 | 1 | 23 |
| `sched::most_urgent`: the most urgent task that can run | 0x80004f36 | 2 | 1 | 1 | | | | |
| the same, a second time | 0x8000517c | 2 | 1 | 1 | | | | |
| the same, for the senders to one task | 0x8000569c | 4 | 1 | 3 | | | | |
| the same, a fourth time | 0x800057ea | 2 | 1 | 1 | | | | |
| `kernel::entry_of`: the entry of an interrupt line | 0x8000539c | 72 | 1 | 71 | 0x80005416 | 72 | 1 | 71 |
| the same, where only the owner is used afterwards | 0x8000547e | 48 | 1 | 46 | 0x800054fa | 48 | 1 | 46 |
| `idle::deepest`: the deepest sleep that is in time | 0x800059e8 | 54 | 1 | 53 | 0x8000592e | 54 | 1 | 53 |
| the same, where no time is left to keep to | 0x800059ac | 1 | 1 | 0 | 0x800059ea | 1 | 1 | 0 |
| `idle::expected`: a task waits for a device that can wake it (a second table) | 0x80005942 | 6 | 1 | 5 | 0x80005980 | 2 | 1 | 1 |
| `kernel::waits_permitted`: every waiting task has a channel (the loop of `permitted` inside) | 0x80004ea8 | 1 | 1 | 0 | 0x80004f64 | 2 | 1 | 1 |
| `timer::wake_expired`: tasks whose time has come can run again (it stores; unrolled in `check`) | 0x8000578c | 2 | 1 | 1 | 0x800057b0 | 2 | 1 | 1 |

In the kernel of `ipc` the debug information ties no loop of the machine
to the most urgent task; why was not looked into.

Of a record the tool first tries the ways that say most: every field in
a register or equal to a value that the model reads. Only if none of
them holds does it try ways that say nothing of a field. In the last row
the code keeps one field of three; two ways hold, of which one says less
than the other and is not counted. There the theorem says nothing of the
field that is not kept.

The loop of the deepest sleep goes round in a third form: a register
counts the rounds up to one that holds how many there are, and the
entries are read through one more register that moves, or not read at
all. It carries two values, the depth and a time of 64 bits, and reads a
time that is there or not. In the last row the code is made for the case
that this time is not there: it loads nothing and keeps the depth alone,
so there is one way, and the theorem says nothing of the second value.

The loop with a loop inside is the first whose proof rests on another
theorem that the tool found: the file for it imports the file of the
inner loop. In `ipc` the compiler made it in the counting form with the
place of an entry computed from the counter (sixteen times the counter
and sixty-four times the counter, added to where the table begins); the
tool reads that sum off the instructions and proves once per file that
it is the place of the entry. In `check` there was one way to try, so
nothing was refused there.

The last row is a loop that stores: it changes the state of an entry of
its table. Its value in the model is the table itself, so there the
theorem says what memory holds: behind the loop every entry of the
slice that the model returns lies in the table, with every field of it
that has one form in memory (those that the loop leaves alone too:
what reads the table next may read them), memory outside the table
is as it was, and so is every register that the loop does not write. It
is stated for a table that does not go round the end of the address
space and for code that lies apart from the table; both are assumptions
about the state at the first instruction. The proof of a round shows
that the words stored are words of the entry of that round, that they
are what the model's new entry is in memory, and that every other entry
is apart from them. That entries of a table are apart is proven once,
not per file. In `check` the compiler unrolled this loop for two
entries; there the table is the two entries, the second where a register
says and the first one entry before it, and no assumption about the end
of the address space is needed.

Thirty-four loops, 487 ways, thirty-four proven, two more that say
less, and 451 refused; for no loop two ways that do not differ in what they
say. Each theorem says: from a state at the first instruction in which
the table lies in memory as described and the registers hold the model's
values, if the loop that Aeneas made of the source returns a value, the
machine arrives behind the loop with that value in the registers, with
memory as it was (for the loop that stores: with the model's table in
memory, and memory outside the table as it was), and with no register
changed but those that the statement lists. Three axioms of Lean, no
solver.

A way that does not hold is refused at the first case of a round that
fails, in about ten seconds; a way that holds takes up to a minute. With
six checks at once `check` takes about fourteen minutes and `ipc` eleven.
Checking the files that were kept is part of `./check.sh`.

Nothing differs between the two kernels: not the template, not the
script, not the part that is proven once. The last two rows are the test
of that: the compiler made one form of them in `check` and the other in
`ipc`, and the tool found which.

What this does not show:

- **Nothing of the core's loops in these two kernels.** 19 of 19 in
  `check`, 15 of 15 in `ipc`. Other kernels and other forms that a
  compiler may choose are not tried.
- **A value that is not kept.** Where the code drops a value of the
  model, the theorem says nothing of it. That the code after the loop
  does not need it is not shown.
- **A table of two entries, where the model reads it by a number.** The
  second read of the table is only covered in the unrolled form, where
  the place is the first entry or the second.
- **The debug information is taken as a hint, and only what the loop
  uses of it is tested.** A wrong case number or place for a field that
  the loop asks for makes a statement that Lean refuses; one for a field
  that it does not ask for is not noticed.
- **The loop alone.** The state at the loop's first instruction is
  assumed. The next section takes that back by the straight code before
  the loop; what the code after the loop does with the result is not
  shown.
- **Memory that changes, in two forms only.** The loop that stores is
  covered where a register moves through the entries (or, unrolled, is
  at one of two) and the stores are words of the entry at that register,
  and where the field that is stored is the one with cases. The area that the theorem leaves open is as long as the
  table and ends where the register stops, which is as far behind the
  table's end as the register points into an entry (24 bytes in `ipc`):
  of those bytes the theorem says nothing, though the loop does not
  write them.
- **Two builds of one compiler.** Another version of the compiler, or
  another target, is not tried.

`build.sh` repeats it for both kernels; by hand, `python3 tools/hints.py
<kernel> dertos_trap img/<name>.md` and then `DERTOS_JOBS=6 python3
tools/find.py <Image> <kernel> img/<name>.json`.

### From the code before a loop, against the model's function

A theorem of the section above begins at the loop's first instruction
and assumes what the registers hold there: where the table begins and
ends, the value so far, the constants that the loop compares with. The
compiler sets those in the instructions before the loop. `tools/enter.py`
takes them in:

- It goes back from the loop as far as the code is straight: no branch,
  no store, no call, and no instruction that another one jumps to. In
  the two kernels that is between two and nine instructions, 170 for
  the 34 loops.
- It works out what that code leaves in each register that it writes, as
  a term of the state before it: a constant, a register and a constant,
  a word of memory, sums and shifts of those.
- It writes `Before`: every line that the loop's theorem assumes, with
  those terms in place of the registers, said of the state before the
  code. The count of the model begins at zero and its values are the
  ones that the model's function gives its loop; in every function of
  the core with a loop that is the whole function.
- It writes the proof: a walk to the loop, each line of the loop's
  condition from the line of `Before` or from the code alone, and the
  loop's theorem joined on (`lean/MC/Find/Entered.lean`, proven once:
  what two stretches of code wrote, one after the other).
- Lean says which lines the code makes true by itself (the value's
  first state, the constants, a count that begins at zero); those are
  taken out of `Before` and the file is checked again.

The theorem `called` of a file under `lean/MC/Find/<Image>/Before/` then
says: from that state, where the model's function returns a value, the
machine arrives behind the loop with that value, with memory as it was
(or the model's table in it), and with no register written but those
listed. For `kernel::allowed` in `check`:

```lean
structure Before (signals : Slice Signal) («from» «to» : Usize) (bits : U32) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = 0x80005506#32
  r0 : (s.get 16#5).toNat = «from».val
  r1 : (s.get 12#5).toNat = «to».val
  r2 : s.get 13#5 = bits.bv
  rest : Steps (s.word (s.get 2#5 + 16#32) + 8#32)
    (((s.get 14#5 <<< 3) + (s.get 14#5 <<< 2)) + (s.word (s.get 2#5 + 16#32) + 8#32)) 12 (signals.val.length - 0)
  more : 0 < signals.val.length
  table : ∀ j (h : 0 + j < signals.val.length),
    Entry s ((s.word (s.get 2#5 + 16#32) + 8#32) + BitVec.ofNat 32 (12 * j)) signals.val[0 + j]

theorem called … (h : Before signals «from» «to» bits s) :
    Gen.Returns (kernel.allowed signals «from» «to» bits) fun r => Leads s (Behind s r)
```

The table's address is now a word of the stack, its end is twelve times
a register after it, and that the result starts as "not found" is no
longer assumed. The model's function `kernel.allowed` is the one that
the proofs of the core are about.

| | Loops | Proven from the code before | Wrong statements refused | None to make |
|---|---|---|---|---|
| `check` | 19 | 19 | 18 | 1 |
| `ipc` | 15 | 15 | 14 | 1 |

A wrong statement says of one register, which a line of `Before`
names, that the code leaves four more in it than it does. For one loop
in each kernel no line of `Before` names such a register, so there is
none to make. No text was written for a loop; the tool reads the loop's
file that the search wrote.

#### Joined with the proofs of the core

A theorem `called` says "where the model's function returns a value".
The proofs of the core (`proofs/DeRTOS/Proofs/`) say of the same
function that it returns a value, and what holds of it. One lemma joins
the two for every function (`lean/MC/Find/Meets.lean`, `meets`): the
function returns a value of which the specification holds and which the
machine has. The tool reads the specification's theorem from the proofs
of the core, by the function's name, and writes the joined theorem
`computes` into the same file. For the loop that wakes tasks, in `ipc`:

```lean
theorem computes (now : U64) (tasks : Slice Task) (s : State) (h : Before now tasks s) :
    timer.wake_expired tasks now ⦃ r =>
      (r.val = tasks.val.map (wake now.val)) ∧ Leads s (Behind s r) ⦄ :=
  meets (DeRTOS.Proofs.wake_expired_spec tasks now) (called now tasks s h)
```

Read: from the state `s`, the machine gets behind the loop, and the
table that is then in memory is the old one with every task woken whose
time has come, as `DeRTOS.Spec` defines it. Nothing in it is conditional
on the model any more, and neither the compiler nor the translation to
Lean is among what it rests on: if Aeneas had made a wrong model of the
source, this theorem would still say what the machine does.

All 34 are joined, with the twelve specifications that the core has for
its functions with a loop (`allowed`, `permitted`, `waits_permitted`,
`attentive`, `settled`, `entry_of`, `most_urgent`, `next_deadline`,
`wake_expired`, `bound`, `deepest`, `expected`).

What this does not show:

- **A loop, not the kernel.** The theorems are about 34 stretches of the
  kernel's entry. That the entry as a whole does what `step` of the
  model does needs them connected: the code between them, and the
  state that each `Before` asks for from the one before. The next
  section connects three of them.
- **Only straight code.** The tool stops at the first branch going
  back. The check that a table is not empty, the case that it is, and
  where the table's address on the stack comes from lie before that.
- **Nothing behind the loop.** What the code does with the result is
  not followed.
- **`Before` is what the loop's theorem assumes, moved back.** It is
  not made simpler: that an end which is twelve times a count after a
  beginning means so many entries is left as it is.
- **The model's function is its loop called once.** That holds for the
  functions of the core with a loop; a function that does more would
  need the walk on the model's side too.

By hand: `DERTOS_JOBS=6 python3 tools/enter.py <Image> <kernel>`, after
the search.

### One stretch after another, against a function that calls three

`idle::rest` of the core decides how deep the machine may sleep. Where
no task waits for a time, it asks whether an interrupt is expected
(`expected`), and if one is, takes the deepest state that the tasks
allow (`bound`) and the table of sleep states has (`deepest`). In the
model that is three calls and an `if`; in the machine three of the 34
stretches, with code between them that the theorems so far did not
follow.

`tools/chain.py` follows it. It reads the calls and the `if` from the
model's function, takes for each call the stretch that the code behind
the stretch before leads to, and follows the instructions between them:
a branch on the result of `expected`, a branch that passes the last loop
by where the table of sleep states is empty, constants set in registers
and stored to the stack, a result stored to the stack. It writes one
theorem: where the model's function returns a value, the machine gets
from the first stretch's first instruction to the place where the ways
meet again, and there holds what tells the results apart and, where
there is one, the depth. `lean/MC/Find/Chain.lean` has what joins two
stretches, said once.

|  | `check` | `ipc` |
|---|---|---|
| Stretches | `Expected`, `Bound2`, `Deepest` | `Expected`, `Bound2`, `Deepest2` |
| From, to | 0x8000592e to 0x80005b32 | 0x8000596c to 0x80005b38 |
| "A depth is returned" is | a word of the stack that is 1 | register `s1` that is 1 |
| The depth is in | register `s1` | a word of the stack |
| Places tried for the depth | 2, 1 proven | 3, 1 proven |
| The wrong statement | refused | refused |

The compiler kept the same two things the other way round in the two
kernels; nothing in the tool or in a proof is written for one of them.
The wrong statement says the constants of the wrong results.

What is assumed is the first stretch's `Before`, and of the later ones
only the lines that neither the code nor an earlier result makes true:
of `bound` the table of tasks and where it ends, that the register with
the number of sleep states holds it; of `deepest` nothing more, because
its bound is the result of `bound` and the branch before it shows that
its table is not empty. Where a word of the stack is written, that it
lies apart from the code. Where the branch passes the loop by, the
model's function is shown to return what it gives its loop to begin
with, and the machine's constant is that value.

The theorem is joined with `rest_spec` of the core as the others are:
the machine arrives with a value of which the specification of
`idle::rest` holds.

#### The other arm: a time to wake for

With a time to wake for, the model's function computes how long that is
from now (`timer::span`), then `bound` and `deepest` as before, and at
last the time to set the timer to: the time to wake for less what waking
from the chosen state takes, a checked subtraction. Two of these four
steps have no loop, and the machine does not keep the model's order: it
computes the span behind `bound`, in the registers that `deepest` then
reads, as a subtraction of two words with a borrow and a mask in place
of the model's `if`.

The tool takes a step of the model without a loop by what is known of
it, not by code of its own: for a function of the core its
specification (`span_spec`), for a checked subtraction that it returns
the difference where it returns a value. The code between the stretches
is followed through every branch it has; what it computes has to make
true what the next stretch asks for, and that is arithmetic on numbers
of two words, which one fixed script does. Behind the last loop the
machine asks whether the subtraction would go below zero and leaves for
the panic if so; where the model's subtraction returns a value, Lean
shows that this way is not taken. Where the arguments `at` and `now`
are, and where the difference is behind the chain, is searched as the
other places are.

|  | `check` | `ipc` |
|---|---|---|
| Stretches | `Bound`, `Deepest2` | `Bound`, `Deepest` |
| From, to | 0x800058d8 to 0x80005a46 | 0x800058ca to 0x80005a36 |
| `at`, `now` in | `s11`/`s4`, `s9`/`s10` | `s2`/`s5`, `s10`/`s6` |
| The depth is in | register `t0` | a word of the stack |
| The time for the timer in | `a1`/`a0` | `a1`/`a0` |
| Ways tried | 12, 1 proven | 8, 1 proven |
| The wrong statement (a constant that is one more) | refused | refused |

Beyond the first stretch's `Before` the theorem assumes where the two
arguments are and the table of sleep states; what `deepest` asks of its
registers the code between makes true. Both are joined with `rest_spec`.

What this does not show:

- **One function.** Both of its arms, each as a theorem of its own; the
  `match` that picks the arm is before the first stretch and is not
  followed.
- **A step of the model without a loop is taken on the model's side
  only where the machine's code for it lies between or behind the
  stretches** and is arithmetic in registers. A function without a loop
  that the compiler left as a call would need its own theorem.
- **Where a branch leaves the chain is guessed from its distance**
  (more than 1 KiB: the panic). A wrong guess makes a proof fail, not a
  wrong theorem.
- **Between stretches only what was met here**: branches, constants,
  stores of a register or a constant to one word of the stack. A table
  that a later stretch reads must not have been stored to on the way.
- **A stretch that stores is not taken into such a chain**; the next
  section has a first one.
- **The first stretch's `Before` is still assumed**, and the chain ends
  where the ways meet, not where the entry ends.

By hand: `DERTOS_JOBS=6 python3 tools/chain.py <Image> <kernel> idle.rest due=none`
and `… "due=some «at»"`, after `tools/enter.py`.

### A stretch that stores, and what reads its table

In the middle of `kernel::decide` the model calls three functions one
after the other:

```lean
let tasks2 ← timer.wake_expired tasks1 now
let run ← sched.pick_next tasks2
let due ← timer.next_deadline tasks2
```

The first changes the table of tasks, the other two read the table
that it returns. In the kernel of `check` the machine's code for them
is three stretches in a row: `Wake_expired` (0x80005782), `Most_urgent4`
where it ends (0x800057e0), one store of a register to the stack, and
`Next_deadline` (0x80005828 to 0x80005886).

`tools/straight.py` writes the theorem. It reads the three lines from
the model, takes for each call the stretch that straight code leads to
(`pick_next` only calls `most_urgent`: the tool looks through it), and
writes the lines as a function `part` of their own with the theorem
that `kernel::decide` is what comes before them, `part`, and what comes
after (`decide_eq`). Then, of `part`:

> from a state in which the first stretch's `Before` holds and the code
> lies apart from the word of the stack that is stored between: where
> `part` returns `(tasks2, run, due)`, the machine gets to 0x80005886,
> the table in memory is `tasks2`, `run` and `due` are in the registers
> in which their stretches leave them, memory outside the table and
> that word is as it was, and so is every register that nothing on the
> way writes.

Nothing of the two later stretches is assumed. What they ask for is
shown from what the first one leaves:

- **The table.** `wake_expired` writes two words of an entry;
  `most_urgent` reads the priority, a byte that the loop never touches.
  So the theorem of the storing loop had to say more than what it
  stores: it now states every field of an entry that has one form in
  memory, and its proof shows for each round that the stores leave the
  other fields as they were. `tools/find.py` writes that for both
  kernels (six fields of a task).
- **The same entry, read by another loop.** Every loop's file has its
  own account of an entry, with the fields that this loop reads. That
  an entry as the storing loop leaves it is an entry as the reading
  loop asks for is one lemma per reader, by the fields' names.
- **How many entries.** The reading stretches are stated for a table of
  two; that the returned table has as many entries as the one before is
  taken from what is proven of the source (`wake_expired_spec`), with
  which the storing stretch is joined.
- **The store between.** The entries are carried across it because
  they lie apart from that word, and the area that the theorem leaves
  open is a list of two areas (`WroteAll`).

|  | `check` | `ipc` |
|---|---|---|
| Stretches | `Wake_expired` → `Most_urgent4` → `Next_deadline` | `Wake_expired` → `Most_urgent_call4` → `Next_deadline` (two sections below) |
| From, to | 0x80005782 to 0x80005886 | 0x800057a4 to 0x80005872 |
| Assumed beyond the first stretch | the code apart from one word of the stack | the code of the called function apart from the table |
| Said by Lean | proven | proven |
| The wrong statement (two registers of `due` exchanged) | refused | refused |

What this does not show:

- **One kernel, at first.** In `ipc` the compiler left
  `sched::most_urgent` as a function of its own and calls it between
  the two other stretches, and the table there has five entries. The
  two sections below add what that needs; the table above has both
  kernels now.
- **Nothing is searched here.** Which stretch a call is follows from
  where the code is, and where a result is from the stretch's own
  theorem; a result that later code moves is refused.
- **Straight code between the stretches only**, with at most one store
  of a word to the stack; the storing stretch has to be the first.
- **`part` is three lines, not the function.** `decide_eq` says where
  they are in `kernel::decide`; `kernel::apply` before them and the
  `match` behind them (with `idle::rest`, whose two arms are the
  section before) are not joined to them.

By hand: `python3 tools/straight.py <Image> <kernel> kernel.decide timer.wake_expired timer.next_deadline`.

### A function with a loop that is called

In the kernel of `ipc` the compiler did not put `sched::most_urgent`
into the entry four times, as in `check`. It left it as a function of
128 bytes (0x800064fe, 43 instructions) and calls it in four places.
The tools so far looked at one function of the image, so they found
neither its loop nor what the four calls compute.

Three things were needed, and each is written by a tool.

- **Its loop.** `tools/find.py` and `tools/enter.py` take the name of
  another function than the entry (`MC_SYMBOL`). The loop there has a
  shape that the template did not cover: it counts to five and moves a
  register through the table, and it reads the same table a second
  time, at the entry that the best task so far names, through a place
  that it adds up from the table's first address and that number. The
  code asks before whether the number is below five and otherwise
  leaves to the panic. The statement gives the table twice, once from
  the moving register and once as five rows from its first address;
  that the branch to the panic is never taken follows. The receiver is
  now an argument and no longer built into the code: a value that is
  there or not, in two registers. Of ten ways to place the values, Lean
  takes one and refuses nine.
- **Its return.** `tools/call.py` adds the code behind the stretch (two
  moves and `jr ra`): from the function's first instruction, where the
  model's function returns a value, the machine gets to the address in
  `ra` with that value in `a0` and `a1`, memory as it was, and so is
  every register but the eleven that the theorem names. Nothing is
  assumed of a calling convention; a function that writes `ra` or does
  not return straight is refused.
- **Each call.** For every place in the entry that jumps to the
  function, the tool writes a file in the form of a stretch: from the
  instructions that set the arguments, through the call and the
  function, to the instruction behind the call. It asks for what the
  function asks for, said of the state before the arguments are set
  (the table at `sp + 856`, no receiver), and for both pieces of code
  in memory. Its theorem has the form that `tools/chain.py` and
  `tools/straight.py` read of any stretch.

| | From, to | Said by Lean | The wrong statement (one register fewer among those written) |
|---|---|---|---|
| The loop, 0x8000650c | | proven (1 way of 10) | 9 ways refused |
| The function `sched.most_urgent` | 0x800064fe to its return | proven | refused |
| The call at 0x80004ff2 | 0x80004fea to 0x80004ff6 | proven | refused |
| The call at 0x80005258 | 0x80005250 to 0x8000525c | proven | refused |
| The call at 0x800056f4 | 0x800056f0 to 0x800056f8 | proven | refused |
| The call at 0x8000580a | 0x80005802 to 0x8000580e | proven | refused |

What this does not show:

- **Three of the four calls are not joined with what is around them.**
  The call at 0x8000580a is, in the next section. The other three lie
  in parts of the entry that no chain covers yet.
- **A function without a frame.** This one stores nothing and keeps
  nothing on the stack. A function that saves registers there needs
  the frame in its theorem, as the hand proofs of `Twice::get` have it.
- **Five rows, written out.** The second reading of the table is stated
  row by row, so the statement grows with the table.
- **Which function to look at is given**: the build script names
  `most_urgent`. That calls of it exist is read from the image.
- **The cost.** The round of this loop has many cases (seven states of
  a task, a receiver or none, a best task or none, five rows); Lean
  needs three and a half minutes and four times the usual limit of
  steps for it.

By hand: `MC_SYMBOL=dertos_core5sched11most_urgent python3 tools/find.py IpcUrgent <kernel> <hints>`, the same with `tools/enter.py`, then `python3 tools/call.py IpcTrap <kernel> IpcUrgent dertos_core5sched11most_urgent Most_urgent`.

### A table of any length, and a call, in a chain

With the function and its calls proven, `tools/straight.py` joins the
three calls in the middle of `kernel::decide` in `ipc` too: the storing
loop, the call of `most_urgent`, and `Next_deadline`. Three things were
different from `check`, and each is now read from the files and not
written per kernel:

- **How many entries.** The table has five. The tool reads the number
  from what the first stretch is given (its moving register runs from
  one place of the stack to another in steps of 80 bytes) and proves
  it from that fact; every entry then has a fact of its own, as the
  two entries of `check` had. Where `check` writes `count : … = 2`,
  nothing changes.
- **An entry seen from another field.** The storing loop sees a task
  from its state's tag (24 bytes in), `Next_deadline` from 32 bytes in,
  the call from the priority (76) and from the task's first byte. Each
  loop's file says where its fields lie from its own point; the tool
  takes a field that two files both name, computes the distance, and
  writes one lemma per reader: an entry as the storing loop says it is,
  is an entry as this reader asks for, that many bytes on.
- **What the code before a loop leaves.** The storing loop's table ends
  where a register points that a later stretch writes, and the call's
  result goes to `a1`, which `Next_deadline` copies to `t0` and then
  writes. So `tools/enter.py` now says, of every stretch, what the code
  before its loop sets and the loop keeps (`Left`, with a theorem
  `leaves`). With it the end of the table is said of the state before
  the first stretch, and a result that a later stretch copies is
  followed to its copy.

The call needs its function's code in memory throughout; that code
lying apart from the table is assumed, as the kernel's own code is.

What this does not show:

- **The length is fixed when the system is built.** Five entries give
  five facts and five cases; the statement and the proof grow with the
  table. A table whose length is not known when the system is built is
  not covered.
- **A called function and stores between stretches** do not go
  together yet: the tool refuses that case.
- **Still three lines of `kernel::decide`**, as in `check`.

### A third kernel, where `idle::rest` is a function of its own

In the kernel of `selftest` the compiler left `idle::rest` as a function
(0x8000797c, 422 bytes) with a frame of 16 bytes, in which it saves `s0`
and `s1`. Its five loops are those that `check` and `ipc` have inside
the entry, but over tables that are arguments here: their length is a
register, not a number fixed when the system is built. The same tools
find them, with `MC_SYMBOL=dertos_core4idle4rest`.

One shape was new. `idle::expected` walks the interrupts and, for each,
reads the task that owns it: a row of the tasks' table at the place that
the interrupt's entry names. In `check` and `ipc` that table had two or
five rows, so the statement listed them. Here it has as many as a
register says. The tool now finds that register (the one the loop
compares the entry's number with before it reads the row), and how the
code makes the row's place from the number (`row_place`: `b + 80 * n`
as the shifts and additions of the code), and states the table as
"for every `k` below the length, a row at `base + 80 * k`".

| Loop | Of the source | Ways | Proven | Refused |
|---|---|---|---|---|
| 0x800079b4 | `idle.rs:72` (`expected`) | 2 | 1 | 1 |
| 0x800079f2 | `idle.rs:19` (`bound`) | 2 | 1 | 1 |
| 0x80007a28 | `idle.rs:47` (`deepest`) | 1 | 1 | 0 |
| 0x80007a60 | `idle.rs:19` (`bound`) | 2 | 1 | 1 |
| 0x80007aa6 | `idle.rs:47` (`deepest`) | 54 | 1 | 53 |

The code before each loop is proven against the model's function too
(`tools/enter.py`), five of five; four wrong statements are refused,
and for `Deepest`, as in the other two kernels, no line of `Before`
names a register that a wrong statement could be made of. Nothing that was proven in `check` and `ipc`
changed: every file there came out the same.

#### The whole function, from its first instruction to its return

`tools/whole.py` proves such a function whole: where the model's
function returns a value, the machine gets from the first instruction to
the address in `ra` with that value where the caller wants it. It does
this for both arms of `idle::rest`. Its stretches are the loops above,
and the code between them is walked. What the caller sees is read from
the debug information, not written per function:

- **The arguments** are where DWARF puts them at the first instruction.
  `now` is a value of two words, and DWARF gives only its low word in a
  register. The tool finds the high word among the caller's stack words
  that the code reads (the word at `sp`), and Lean decides which pair is
  right.
- **The result** is 24 bytes at the address in `a0`: two values that
  are there or not, with tags and fields where the layout in DWARF puts
  them (`Told0`, `Told1`).
- **The frame** is 16 bytes below `sp`. Back at the caller, `s0` and
  `s1` are as they were and `sp` is too. Memory is unchanged outside the
  frame and the result, and so is every register outside a list
  (`WroteAll`).
- **A table that may be empty** is taken both ways. If it has entries,
  the loop's theorem is used. If it has none, the model's function
  returns what it gives its loop to begin with (a lemma per function,
  `<f>_empty`), and the code that passes the loop by is walked. The
  none arm has six ends this way, the other arm four.
- **Between stretches**, what a stretch's theorem says it leaves alone
  carries the frame's words and the registers that a later part needs.
  A value that the code makes before one stretch and a later stretch
  reads (`spare`, the time left, made before `Bound2` and read by
  `Deepest2`) is proven where it is made and carried. Every loop file
  now has a lemma `kept`: an entry or a row still holds in a state whose
  memory is the same on its bytes. With it, the tables are carried
  across the stores into the frame, from the fact that they lie apart
  from it.

| Arm | Stretches | Ends | Said by Lean | The wrong statement (the arm's tag the other way) | Lean's time |
|---|---|---|---|---|---|
| `due = none` | Expected → Bound → Deepest | 6 | proven | refused | 30 s |
| `due = some at` | Bound2 → Deepest2 | 4 | proven | refused | 1 min 37 s |

Both are joined with `rest_spec`, as the chains in the entry were. The
tool's search (the two words of `now`, the stretches, a second pass
that drops what a theorem does not use, the wrong statement) takes 11
minutes. The theorems assume only what lies outside the function: the
arguments where DWARF says, the tables in memory, the code, the frame
and the result apart from each other and from the tables.

What this does not show:

- **The two calls of `rest`** in the kernel of `selftest` are not yet
  joined with the function's theorem.
- **A function that calls another** is not covered. `rest`'s loops are
  inside it.
- **The areas lying apart** are assumed, as for the kernel's own code.
  A caller has to show them.

### A function that calls another

`kernel::consistent` (0x80008032, 128 instructions) is the run-time check
of the kernel's state (ADR 0010). It has a frame of 32 bytes, in which it
saves `ra` and `s0` to `s5`. It runs three loops over the tasks
(`settled`, `waits_permitted` with a loop over the channels inside it,
`attentive`) and then calls `sched::most_urgent` (0x80007b22, 45
instructions), which the compiler also left as a function. The model
reaches it through `pick_next`, a function of one line that the tool
unfolds. The result is a `Bool` in `a0`.

(The step was first meant for `kernel::bill`, which calls a function
too. `bill` ends in a jump to `memcpy`, whose misaligned way is not
proven in this image, stores into a task's entry and returns a record of
24 bytes. `consistent` asks for the same new things and none besides, and
it is the check that ADR 0010 relies on.)

What was new, each done by a tool and not written for this function:

- **The callee from its first instruction.** `most_urgent` asks first
  whether the table is empty (`beqz a1`). `tools/call.py` now proves the
  function from that instruction: both ways, the empty one walked to the
  return (`Entered`, `empty`, `entered` in its `Back` file). A call walks
  only to the callee's first instruction and uses that theorem, because a
  walk cannot step through code of another image.
- **The callee's code** is a second image. The caller's statement says it
  is loaded and lies apart from the frame (`apart_most_urgent_call_callee`),
  so that it is still loaded after the frame's stores.
- **`match` on the callee's result and on an argument.** The argument
  `current` is an `Option Usize` in `a4` (tag) and `a5`; the arm is picked
  as for `idle::rest`, from the tags in DWARF. The callee's result is
  taken both ways, `none` and `some next`.
- **The result in a register**, with no area for it in the statement.
- **What the code before the first loop leaves** in saved registers
  (`s2 = a5`, `s3 = a4`) is carried to the end, where the code reads
  them.
- **A comparison of two numbers.** For `current = some tid` the model
  returns `tid = next`; the code computes `seqz (s2 ^ a1)`. For that the
  number in a word must be the number of the model, so `Kept` of an
  `Option Usize` (what a loop leaves) now also says that the number is
  below `2^32`. The loop's theorem shows it from its counter. All six
  loops of that kind in the three kernels came out proven with it.
- **A line that says nothing of the machine** (`0 < channels.length`) is
  an assumption of the statement now, not something to be proven from the
  others; and whether a line follows from the others is tried without the
  line itself.

| Arm | Stretches | Ends | Said by Lean | The wrong statement (the arm's tag the other way) |
|---|---|---|---|---|
| `current = none` | Settled → Waits_permitted → Attentive → Most_urgent_call | 31 | proven | refused |
| `current = some tid` | the same | 31 | proven | refused |

Both are joined with `consistent_spec`: where the model returns, the
machine gets to its caller with `a0` = 1 exactly when the kernel's state
is `Consistent`. The search of one arm takes about 11 minutes.

What this does not show:

- **Channels.** The theorem assumes at least one channel (`a3 ≠ 0`): the
  loop over the tasks was found only with its inner loop entered, and
  the code asks `beqz a3` inside it.
- **The calls of `rest` and of `consistent`** in this kernel are all in
  the test code that compares the core with its model
  (`dertos_model::agree_on_step`, `compare`, `agree_on_consistent`), not
  in the kernel's entry. In the kernels of real systems the compiler put
  both functions into the entry: the next section.
- **The areas lying apart** are still assumed.

### The check where the compiler put it into the kernel's entry

In the kernels of `check` and `ipc` there is no function `consistent`:
the compiler put it into `dertos_trap`, at line 458 of
`dertos-kernel/src/lib.rs`, `if !consistent(…) { halt(StateCorrupt) }`.
Its result is in no register. It is where the code goes on: into the
rest of the entry, or to the call of the halt. `tools/whole.py` takes
such a copy too, from its first stretch to that place:

- **Where the copy is** comes from the debug information (an
  `inlined_subroutine` with its address ranges), and so do the places of
  its arguments: `current` in `s3` (`check`) or `s8` (`ipc`), `last` in
  two registers, the length of `tasks` as a constant (2 or 5). A table
  whose length is a constant is never empty, and the proof says so instead
  of walking the code for an empty table.
- **The two places** where the caller goes on are the first pair that
  every way out of the copy passes and from which the ways do not meet
  again. Which is which comes from the model: behind the first loop it
  returns `false` without a further call, and the code goes to the halt
  there. The statement is `s.pc = if r then <on> else <halt>`.
- **`current`** is an `Option` that the kernel makes of a number, with
  `usize::MAX` for none (`(current != IDLE).then_some(current)`). No
  word holds its tag. The value meaning none is the one that the code
  compares the register with (`li a0,-1`, then `beq s3,a0` in `check`,
  `beq s8,a0` in `ipc`).
- **What the code between two stretches sets** for a later one (the
  address of the channels, loaded from the caller's stack and moved by
  four) is said of the first state: `s.word (sp + 72) + 4` in `check`,
  `s.word (sp + 76) + 4` in `ipc`.
- **Stores into the caller's stack.** In `check` the code between the
  first two stretches stores two words of the caller's (at sp+12 and
  sp+60). The statement names those two words as what may change
  (`WroteAll`); what it assumes is that the tables lie apart from the 52
  bytes from sp+12 to sp+64, as for a frame, and the proof uses that
  hull where a lemma asks for one area (`WroteAll.within`). (The walk
  `checked` of stage 4, written by hand, assumed the same 52 bytes.) The
  statement first named the whole hull; the next section needed the word
  at sp+40 in between. In `ipc` nothing is stored, and the statement
  says that all of memory is as it was.
- **The wrong statement** has the two places swapped.

| Kernel | Arm | Stretches | Goes on at / halts at | Said by Lean | The wrong statement |
|---|---|---|---|---|---|
| `check` | `current = none` | Settled → Waits_permitted → Attentive → Most_urgent | 0x80004f86 / 0x80005016 | proven | refused |
| `check` | `current = some tid` | the same | the same | proven | refused |
| `ipc` | `current = none` | Settled → Waits_permitted → Attentive → Most_urgent_call | 0x8000500c / 0x800050a0 | proven | refused |
| `ipc` | `current = some tid` | the same | the same | proven | refused |

Each is joined with `consistent_spec`: where the model returns, the
machine goes on into the entry exactly when the kernel's state is
`Consistent`, and to the halt otherwise. In `ipc` the last stretch is
the call of `most_urgent`, with that function's theorem.

What this does not show:

- **`check` has no channels.** The stretch of `waits_permitted` was
  found only with its loop over the channels entered (`s2 ≠ 0`). The
  system `check` declares no channel, so in its kernel that assumption
  never holds, and the two theorems about `check` say nothing about a run
  of that system. They show that the tool handles stores into the
  caller's stack. `ipc` has two channels; there the assumption holds.
- **What the entry does with the answer** is not joined with this. The
  code before the first stretch is: the next section.

### From the reads of the check's arguments

The entry reads `current` and `last` just before the check
(`self.read(self.current)`, lib.rs:456). The kernel keeps both twice
(`Twice<T>`, ADR 0024): the value, then its mirror with every bit
inverted. Reading one compares the two and halts the system with
`Halt::StateCorrupt` where they do not fit. The compiler put the reading
of `current` into the entry (a `xor` and a branch); for `last` it calls
`Kernel::read<u64>` (12 instructions), which returns or calls the board's
`halt`. `tools/reads.py` joins this code with the theorems of the
previous section:

- **Where it begins.** Back from the copy's first stretch through code
  that only one way reaches, to where the loop before it is left
  (0x80004df2 in `check`, 0x80004ea4 in `ipc`).
- **What it reads.** The values that the code leaves in the registers
  the copy's statement names, followed from there: `current` and `last`
  are words of memory at the start (`s.word (s8 + 824)` in `check`,
  `s.word 0x80100728` in `ipc`).
- **Which words are a value and its mirror** comes from the layout of
  `Twice<T>` in the debug information (`is` at 0, `not` after it), for
  the type of the argument in the model (`usize`, `u64`). The code's own
  comparisons are not read. Lean judges whether they are the ones the
  statement says.
- **The halt.** Every way that does not go on ends in a call of
  `Board::halt`. The reason is the constant the code puts into a2 (4),
  named from the enumeration `Halt` in the debug information
  (`StateCorrupt`).
- **The call of `read<u64>`** has a theorem of its own, written by the
  same tool: the function returns exactly when the two words of the
  mirror are the value's inverted, and otherwise enters the halt with
  `StateCorrupt`. Its control pairs the words crosswise.
- **The copy's statement** is said of the state at the first read: a
  register that the code before writes is replaced by its value, and the
  two arms of `current` become one line, `OrNone`: the word is the value
  meaning none (`usize::MAX`), or the number. The proof takes the arms
  apart and uses each arm's theorem.

The statement:

    Intact s ∧ Consistent tasks channels (answer current) last
      → the entry goes on (0x80004f86 / 0x8000500c), having written only
        the registers and stack bytes named
    ¬ (Intact s ∧ Consistent …) → Halted u
      (Board::halt entered, a2 = 4 = Halt::StateCorrupt)

`Intact s` says that each of the three words of the mirrors is the
inverted word of the value. The wrong statement takes the word after
the mirror of `current` as that mirror.

| Kernel | Theorem | From, to | Said by Lean | The wrong statement |
|---|---|---|---|---|
| `check` | `read<u64>` | 0x80004310 to its return or the halt | proven | refused |
| `check` | `kernel.consistent` from the reads | 0x80004df2 to 0x80004f86 or the halt | proven | refused |
| `ipc` | `read<u64>` | 0x80004310 to its return or the halt | proven | refused |
| `ipc` | `kernel.consistent` from the reads | 0x80004ea4 to 0x8000500c or the halt | proven | refused |

The tool takes about 30 seconds per kernel.

What this does not show:

- **That the words are the kernel's fields.** The statement names them
  by their addresses. In `ipc` they are constants, and the debug
  information puts `current` and `last` of the kernel there (`SYSTEM`
  holds the kernel at 0; the fields are at 0x728 and 0x730). In `check`
  they are said from `s8`, which is the kernel's address only by what the
  code before did; the statement does not say so.
- **What `Board::halt` does.** It is entered; the board's code is not
  proven.
- **`check`**, as in the previous section: no channels, so its
  statement never applies to a run of that system.

### Proofs moved to another build

The proofs of `images_intact`, `memcmp`, `memcpy` and `Twice::get` were
written by hand, for their bytes in the kernel of `check`, and so were
the theorems in `KernelCalls.lean` by which a walk passes a call of them.
The kernel of `ipc` has the same functions: `images_intact`, `get` and
`read` at the same addresses, `memcmp` and `memcpy` 224 bytes further
up. Their bytes differ where the code calls or jumps across: `get` calls
`memcpy` and `memcmp` at their new places.

`tools/moved.py` writes such a proof again for the other build. It
changes the names of the images and of the proofs, and every address in
the text by where its function lies there: the same distance from the
entry of the image it is in. An address that lies in no image given
stops it. Nothing in the tool says that the code is the same; that is
what Lean finds when it checks the moved proof against the bytes of
`ipc`. A control moves every address two bytes too far, and Lean must
refuse it.

| Proof in `check` | Moved to `ipc` | Said by Lean | Moved two bytes too far |
|---|---|---|---|
| `images_intact` (`Kernel.lean`) | `IpcCheck` | proven | refused |
| `memcmp` | `IpcMemcmp` | proven | refused |
| `memcpy` | `IpcMemcpy` | proven | refused |
| `Twice::get` | `IpcGet` | proven | refused |
| the calls (`KernelCalls.lean`) | `IpcCalls` | proven | refused |

The five take a minute and a half. The moved files are in
`lean/MC/Moved/`; the images of `ipc` that they are about are made like
those of `check`. With them, `loops.py` finds theorems for the calls in
`ipc`'s entry (the section on the kernel's entry above).

What this does not show:

- **That a proof moves to any build.** It moves where the compiler made
  the same instructions and only their places differ. Where it made
  other code, Lean refuses the moved proof, and a person writes one.
- **Anything that the proofs did not show in `check`.** A moved proof
  says what the original says, of other bytes.

On the way, `build.sh` was found to make an image of `memcpy` that is
not the one the proofs use: since `image.py` prefers the function whose
name is the one given, `memcpy` gave the 8-byte entry alone and not the
function after it. It now names the two by `emcpy`.

### What the entry does after the check

Where the check says yes, the entry moves the table of tasks that
`resume` returns (`memcpy`, 400 bytes in `ipc`, 160 in `check`) and
goes on in `Kernel::check` (lib.rs:409), which the compiler put into
the entry too. That reads when the images were last checked, a value
kept twice; if a check is due, it checks the images (`images_intact`)
and the saved registers of every task (a loop that calls `Twice::get`),
and keeps the new time twice. Every way that finds a fault calls the
board's `halt`. `tools/onward.py` writes the theorem of this code, from
where the reads' theorem leaves the entry to where the copy of `check`
ends (the debug information gives its range):

- **The ways** are followed from the start. A call is passed by the
  theorem of the function called (`memcpy` exact, the read, `images`
  and `get` in the frame form); a loop by its theorem from `loops.py`.
  What follows a loop after which every way ends is a theorem of its
  own (`rest_<address>`): one proof over all ways took ten gigabytes.
- **What it assumes** of the state at the start is what the theorems
  used ask for: the code images loaded; for each register through which
  memory is written or read, one window that holds every area at a
  constant distance from it, and that is apart from the code and from
  the other windows; the table of images apart from the stack.
- **What it says:** the machine comes to the end of `check` with some
  registers and some bytes written, the copied bytes equal to those
  copied from; or it enters the halt with reason 3 (`BadImage`) or 4
  (`StateCorrupt`) in a2.
- **Joined.** `continues` joins it with the reads' theorem: from the
  reads of the check's arguments, through the check, to the end of
  `check` or a halt. Where the check says no, the machine halts. In
  `check` the reads' theorem lets two words of the stack change; what
  `onward` assumes of code and words is carried across them through the
  window of the stack pointer, which holds both.

| Kernel | Theorem | From, to | Said by Lean | One byte more copied |
|---|---|---|---|---|
| `check` | `onward` | 0x80004f86 to 0x8000509e or the halt | proven | refused |
| `check` | `continues` | 0x80004df2 to 0x8000509e or the halt | proven | refused |
| `ipc` | `onward` | 0x8000500c to 0x80005128 or the halt | proven | refused |
| `ipc` | `continues` | 0x80004ea4 to 0x80005128 or the halt | proven | refused |

The tool takes two minutes for `check` and four and a half for `ipc`,
where Lean needs 8.3 GB.

What this does not show:

- **What `check` computes.** The theorem says where the machine comes
  and what it may have written, not which time it returns or keeps, nor
  that it halts exactly when an image or a saved register is damaged.
  What the halt does is not proven either, as before.
- **That the windows are where the kernel's data is.** They are
  assumptions of the theorem, said of registers and stack words.

### Up to where the guard of the entry's `match` decides

After `check` the entry saves the registers of the task that ran, if one
did (`Kernel::save`: `Twice<Context>::set`, a copy of 128 bytes, a loop
that inverts 31 words into a buffer on the stack, two copies of 124
bytes and a store), and then decides the first arm of `match (current,
trap)`: a task whose stack pointer is outside its stack has faulted. The
compiler put `config::stack_holds` of the core into that guard, and
threaded both into the code after: there is no function boundary.
`tools/guard.py` writes the theorem of this stretch, from where
`onward`'s theorem leaves the entry:

- **Where the ways end** comes from the debug information: at the first
  instruction that belongs to no line of the stretch (line 0, the line of
  the statement that holds the guard, or a later one). Code at such a
  place that only goes straight on to another is passed: in both kernels
  a task number with no record jumps from there to the fault. In `check`
  the fault is jumped to and "holds" too; in `ipc` "holds" is reached by
  falling through and the fault is code of line 555, where the compiler
  already began the next statement.
- **The model's side** comes from the debug information too: where the
  arguments of the copy of `stack_holds` are (the number of the task in
  a register, the tables as a pointer and a length in words of the
  stack or a constant, `low` and `high` as one word of the stack, which
  RISC-V's empty range `sp..sp` makes one variable), the layout of
  `TaskConfig` (48 bytes, `stack` at 36) and `Region` (20 bytes, `base`
  at 8, `size` at 12), and which fields the model reads. How the code
  finds a row (shifts of the index added) is read from its loads, and
  is a lemma that Lean checks. The records that `save` writes are a
  table too, as many rows as the branch before them allows.
- **What it says:** `idle`: where the number kept for the task that ran
  means none, the machine comes to the code for no task, having stored
  a few registers on the stack. `holds`: where a task ran, it comes to one
  place if the model's `stack_holds` answers true and to another if it
  answers false. `computes` joins that with `stack_holds_spec`, and
  `guard` says both cases of `current` (`OrNone`, as the reads' theorem
  states it). Each names the registers written and the areas: words of
  the stack, the buffer, and the record of the task (256 bytes at
  `base + 256 * tid`). Lean checks the frame with lemmas that pass a
  copy, a loop's bytes and a store (`WroteAll.copy`, `WroteAll.patch`).
- **The control** is the same statement with the two places swapped,
  which must be refused.

| Kernel | Theorem | From | No task ran | True | False | Said by Lean | Places swapped |
|---|---|---|---|---|---|---|---|
| `check` | `guard` | 0x8000509e | 0x800050b0 | 0x8000565e | 0x8000516a | proven | refused |
| `ipc` | `guard` | 0x80005128 | 0x8000513e | 0x800051ee | 0x80005250 | proven | refused |

The tool takes 12 minutes for `check` and 13 for `ipc`, with the control.
Two of the faults found while it was written: the frame tactic hung
because `refine` against a state of another form made Lean unfold the
whole state to compare (each alternative is now `with_reducible`); and
`try a; b` in a macro is `try (a; b)`, which skipped the alternatives of
a side condition where the rewrite before them found nothing.

What this does not show:

- **What `save` stores.** The theorem says which bytes it may have
  written, not that the record holds the registers and their inverse:
  the loop's theorem says only where it writes.
- **What comes after.** From the places where the guard has decided the
  compiler decodes the event and calls the core's `step`, with code of
  the shell and of the core interleaved.

Joined with the theorem before (`tools/decided.py`). The number of the
task that ran is in the register into which the first read loaded it
(`s3` in `check`, `s8` in `ipc`), and nothing writes it before the
guard; so `reads.py` now also states, where the check goes on, every
register that holds a value read at the start and that the copy of the
check leaves alone, and `onward.py` carries those on in `continues`
where its stretch leaves them alone too. `decided.py` reads the
statements of `continues` and `guard` and writes the theorem from the
first read on: where the values are intact and the state is consistent,
the machine enters the halt (an image or a saved register damaged), or
comes, for no task, to the code for that case, and for a task, to one
place if the core's `StackHolds` holds and to the other if not; where
not, it halts. What the guard assumes is assumed of the start, with the
registers put in that the code before leaves alone or names the value
of (in `ipc` the base of the records is a constant), and carried across
that code: each word it reads lies apart from the areas written, and its
two tables apart from that code's two windows, which are four new
assumptions. The registers and areas that may have changed are those of
both stretches, the areas as two lists joined. The control is again the
statement with the two places swapped.

| Kernel | Theorem | From | No task ran | Holds | Does not | Said by Lean | Places swapped |
|---|---|---|---|---|---|---|---|
| `check` | `decided` | 0x80004df2 | 0x800050b0 | 0x8000565e | 0x8000516a | proven | refused |
| `ipc` | `decided` | 0x80004ea4 | 0x8000513e | 0x800051ee | 0x80005250 | proven | refused |

Lean needs ten seconds for each; `reads.py` and `onward.py` run again in
three minutes (`check`) and five (`ipc`).

## How

- `lean/MC/Machine.lean`: a machine with a program counter, 32 registers
  and memory; fifteen kinds of instruction; a decoder for their 32-bit
  and their compressed forms; `run`. About 250 lines that import
  nothing, so that the official model's version of Lean reads them too.
- `tools/chain.py`, `lean/MC/Find/Chain.lean`: stretches joined along a
  function of the model that calls several functions with a loop.
- `tools/straight.py`: a run of calls the first of which changes a
  table that the others read.
- `tools/call.py`: a function with a loop that the compiler left as a
  function: its return, and every call of it as a stretch.
  `tools/straight.py` joins such a call with the stretches around it.
- `tools/whole.py`, `lean/MC/Find/Frame.lean`: a function with a frame
  of its own and loops inside, from its first instruction to its
  return, both cases of every table that may be empty.
- `tools/onward.py`, `lean/MC/Find/Onward.lean`: a stretch of the entry
  with calls, loops and halts, from one place to another; joined with
  the theorem before it where that keeps the memory.
- `tools/enter.py`, `lean/MC/Find/Entered.lean`: from the straight code
  before a loop to behind it, against the model's function;
  `lean/MC/Find/Meets.lean`: such a theorem joined with a specification
  that is proven of the source.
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
- `fault` goes through the table of two tasks in a loop with a flag in
  a register. The loop needs no statement: the flag is a constant each
  time, so the walk goes round twice. One lemma says what the body does
  to one task, in any state, and is used twice.
- A loop that stores is stated with `State.fill`, the state with an
  area of memory set to one byte, with `State.copy`, the state with an
  area holding what another held, or with `State.patch`, the state with
  an area holding what a function says of each place. Lemmas say that a store next to
  such an area gives a larger one, that two areas side by side are one,
  and that code apart from the area is still loaded; the tactics move a
  `fill` or a `copy` below the writes to registers, as they do with
  stores.
- `tools/compare.py` compares the decoder with a disassembler: all 590
  instructions of the twelve different machine codes agree, and the
  2068 of the kernel's entry that the machine has.
- A loop that stores nothing can be stated without knowing what it is
  for: the state after it is the state before it with some registers
  set to some value. `tools/loops.py` writes that and the proof. The
  walk that it uses, `walk_all`, goes both ways at a branch that the
  facts do not decide, and the tactic `only_wrote` closes each end: the
  state reached differs from the one that the loop met in the listed
  registers only (`State.frame`). For code that stores, `only_wrote …
  in [(a, n), …]` says the same with the `n` bytes from `a` on
  rewritten, for each area of the list (`State.frame_in`), and `ways_at`
  takes the ways of a walk that stand at one address.
- A function is passed like a loop, by a theorem that gives the state
  behind it as the state in front of it with some registers written and
  some bytes rewritten, at the return address. For `memcpy` and
  `Twice::get` that theorem follows from the one that says what the
  function does; that no run of the machine changes what is behind `x0`
  (`run_reg_zero`) is needed for it, because the older theorem speaks of
  the registers that a function keeps, and `x0` is none of them. For a
  function without a loop it is a walk on every way to the return
  (`walk_out`). Where a walk uses such a theorem, `side` shows what the
  theorem asks for: it is at hand, or it is arithmetic on two addresses
  at constant distances from one register, or it follows from areas at
  hand; and `settle` brings the state behind the call into order, with
  the place to go on at worked out from the return address.

## What it does not show

- **The machine is hand-written**, and only begun to be tied to the
  official RISC-V model (Sail, generated for 32 bits, see ADR 0031).
  What exists is outside this repository, because the model's support
  library for Lean has no licence yet. There Lean proves two things.
  The model's own functions for reading and writing a register do to
  its state what `get` and `set` do to the machine's, for all 32 by 32
  pairs of registers. And for seventeen of the machine's thirty-one
  forms of instruction (`add`, `sub`, `sll`, `sltu`, `xor`, `srl`, `or`,
  `and`; `addi`, `sltiu`, `xori`, `ori`, `andi`; `lui`; `slli`, `srli`,
  `srai`) the model's code leaves the registers as the machine's
  `exec` does and the memory alone. The lemmas about the registers, the instructions with
  a constant and `lui` rest on the three axioms. The other two also
  list some of the model's own 75 (nine for the instructions on two
  registers, five for the shifts) although no instruction of theirs
  uses one: the model defines a group of instructions in one function,
  and those groups also contain floating-point and atomic instructions,
  parts of which the model leaves to the platform. Not tied yet:
  `auipc` and `mul`; the loads and stores, the branches and the jumps, which need the model's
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
- **`set` and `fault` are proven for what they touch, and for this
  system.** The definition of how a task lies in memory names what the
  two functions read or write: the state, the task that was sent to,
  what a fault means, and the kept notifications. The other fields of a
  task are not described yet, and a number is checked only as far as
  the two functions tell it from others (see the table of wrong
  layouts above). The code is compiled for a table of two tasks (the
  bound is a constant in it), and the theorems are about two. The model
  fails for a task that is not in the table. There `set` calls the
  function that stops the kernel, and that way through its code is not
  walked, because the theorem is about a task of the table. `fault` has
  no such check at all (see below): its theorem holds for a task of the
  table and says nothing else. And an effect has other forms than the
  three that these functions return, which `EffectAt` does not
  describe.
- **One call of a function with a frame.** `saved` calls `get`, and the
  proof of the one uses the theorem about the other. That is two frames
  deep and one place in the image. The kernel's entry calls sixteen
  functions in 49 places; eight of the sixteen have a theorem now. How
  the assumptions about where things lie carry through many calls is
  not known yet. They grow at each
  level: `saved` assumes 416 bytes of stack and four pieces of code.
- **Where the kernel's state lies is taken from the image.** `saved`
  reads the registers of a task at `0x80100138`, an address that the
  linker chose. The theorem holds for this image; a new build may put
  the state elsewhere, and then the statement changes with the bytes.
- **What `started`, `get` and `saved` have to do is written by hand.** For the
  functions of the core the statement is the model that Aeneas made,
  which nobody wrote. For `started` it is thirty lines of Lean that a
  person has to read against twenty lines of Rust in three crates; for
  `get` three lines against one. The theorems also assume where things
  lie: the frame apart from the result and from what is read, the code
  apart from the frame and the result. In a system that follows from
  the layout, which is not part of the statement. And `started` is
  compiled for a table of two tasks.
- **`memset` and `memcpy` are proven for an area below the top of the
  address space.** The theorems assume that the address after the last
  byte is still an address. Rust and C promise that of every object, so
  a correct caller gives it; a proof of a caller has to show it. And the
  theorems say what the bytes of this build do, not how long they
  take.
- **`memcpy` is proven on two of its three ways.** For sixteen bytes or
  more between addresses that do not lie alike in a word, nothing is
  proven; that way is 75 of its 123 instructions, and the only one on
  which it writes to its frame. A caller with such areas has no theorem
  to use.
- **It is not automatic.** Where a loop is, and what holds each time
  round it, was written by hand for each machine code, and so were the
  lemmas about the table version. For the kernel's function the proof is
  about 640 lines. Its first version, which stated each of 19 blocks
  without a loop inside, had about 1000; those statements are gone. The
  statements of the loops are left, and they name addresses and
  registers of this build. Every build gives new machine code, so this
  is the part that has to go next. A first step is there:
  `tools/outline.py` reads the loops of a function from the image, and
  for each where it begins and leaves, which registers and memory it
  writes, and which loops lie in it. That is the frame of a loop's
  statement; what holds each time round still has to be told, or taken
  from the proofs of the source. For the five loops of `images_intact`,
  the three of `memset` and the one of `started` it gives the registers,
  the stores and the ways out that the statements written by hand name.
  A second step is `tools/loops.py`, which writes that frame as a
  theorem with its proof for 30 of the 31 loops of the kernel's entry.
  What a loop computes or stores is in none of them. A walk that uses
  them is still written by hand, and so is the theorem of a function
  that a loop calls.
- Nothing traps and no interrupt arrives: the functions do none of
  that. The machine has no privilege levels.

## Found on the way

- The calling convention is part of the statement: both compilers rely
  on `a1` holding the byte with its upper bits zero.
- Linear arithmetic in Lean is the weakest part of the tooling here.
  The decision procedure is not complete, and it gets worse with facts
  that it does not need. In the proof of `started` it failed to show
  that `48 * t + 40` is at most 96 for a 32-bit `t` of 0 or 1; it did
  not come back from "twenty times a number that is not zero is not zero";
  and a goal about one area that it proved alone was beyond it with the
  facts of six other areas at hand. The cures: say a place by its
  offset in an area and not by its address, give the tactic for "still
  loaded" only the facts about the code's own area, split a small case
  by hand, and remove facts after their use. A tool that writes such
  proofs has to do the same. In the proof of `memcpy` two more showed.
  A branch that cannot be decided is one that the arithmetic has to fail
  on twice, and with the plain fact "the areas are at least `n` apart"
  in view it searched for minutes before it failed; the same fact kept
  inside a structure, which it does not open, cost nothing. And a true
  equation between two addresses in view kept it from a goal that it
  otherwise proves at once.
- An assumption of a theorem can be shown to be needed. `memset`
  compares the first address with the address after the last. If the
  area ends exactly at the top of the address space, that address has
  come round to zero, and for fewer than sixteen bytes the code returns
  without a store. This is proven of the bytes (`nothing_at_the_top`),
  next to the theorem that assumes it away. It is no fault of the
  code, because no object of Rust or C ends there; but it is a fact
  about the image that no test of the source would show, and the
  caller's proof owes the assumption.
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
- A function in an image can be less than the function in the source.
  The source of `fault` checks that the task is one of the table, as
  every index in Rust is checked. The bytes of `fault` do not: they are
  called from one place in this image, and the compiler dropped the
  check. So `fault_agrees` assumes a task of the table, and has to. For
  another number the model fails and the bytes write outside the table.
  What makes the number right at that one place is owed by whoever
  proves the caller; it has not been proven here.
- A number of the model is as wide as the machine that the model is
  for, and the model leaves that open: 32 or 64 bits. A relation "the
  word is the number modulo 2^32" looks natural and is wrong. With it
  the statement about `fault` is false: a task that waits for task
  2^32 + 1 continues in the bytes when task 1 is stopped, and does not
  in the model. The relation here says that the word holds the number.
- With the bytes of two functions in memory, the step that shows "the
  code is loaded" took the wrong one of the two facts and failed. It
  had asked for "a fact of this form" before it knew which code it was
  about.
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
- **Lean's kernel pays for every byte of a large array.** With the 5972
  bytes of the kernel's entry as one array, checking that one instruction
  decodes took the kernel about 0.2 seconds, and 4000 such lemmas did
  not finish in twenty minutes. With the code as 24 arrays one after
  another, and each lemma about its own piece, all of them check in
  about a minute. One file with all 4000 lemmas also failed in another
  way: Lean could not start a thread for each. So there is a file for
  each piece.
- **Linear arithmetic did not end on a step that is no power of two.**
  For a loop that goes by 8, `omega` decides at once that the pointer
  has not arrived when more than one round is left. For 12 the same
  question (`12 * (k + 2) < 2 ^ 32`, so `12 ≠ 12 * (k + 2) % 2 ^ 32`)
  was not answered within the limit, with or without anything else in
  view. "So many steps ahead" is now a word of its own (`Steps`) with
  three lemmas, proven once with the product made a variable, and no
  proof of a loop looks into it. The first run of the tool proved 13
  loops, this one change made it 17.
- **Arithmetic that reads everything at hand.** At every instruction a
  walk shows that the code is still loaded, which means for every store
  so far that it did not go into the code. That was left to linear
  arithmetic, and linear arithmetic reads every fact at hand before it
  begins. In one round of the largest loop, with twenty values loaded
  and eleven branches decided on the way, the walk took 150 seconds.
  The question is nearly always whether a few bytes at a constant
  distance lie within an area that is known to be apart from the code,
  which is a comparison of two numbers. With a lemma for that
  (`Apart.of_offs`), tried first, the same walk takes 15 seconds.
- **Ways multiply.** A walk goes both ways at a branch that the facts do
  not decide, and round a loop it does so again on every way. Twenty
  ways through a round are four hundred through two. What was
  needed was a place where the ways meet again: the head of the loop,
  with a theorem for what follows from there. That is the form by
  rounds above.
- **To compare by definition does not end.** Three times in the step
  with calls a tactic asked Lean whether two things are the same by what
  they are defined to be, and Lean began to compute with 32-bit numbers
  as unary ones. `assumption` compared the goal with a fact about other
  addresses; it now compares as written. `subst_vars` works out both
  sides of an equation that names nothing, and met `2 < v - 2` for a
  signed comparison of an unknown word, which `blt` had left among the
  facts; the walk now has a substitution of its own that takes an
  equation as it is written (`unname`). And a lemma for "a part of an
  area at a constant distance" was tried on an area that begins at a
  constant address, `0x80100098`, which Lean then tried to see as a sum.
  Each time the error was "maximum recursion depth", which the `first`
  and `try` of a tactic do not catch: the alternative after it is never
  tried.
- **A state has to be in order before a walk goes on.** Behind a loop
  whose theorem leaves bytes open, the area is written with the state in
  front of the loop, which is the whole walk so far. A walk that went on
  from there did not end in ten minutes: every question about that area
  had the walk inside it. With the state brought into order first
  (`settle`) the same walk takes twenty seconds.
- **A check that does not end is no refusal.** The tools that try wrong
  statements gave each a time, and counted a statement as refused when
  the time was up. One wrong statement of the longer walk was "refused"
  so. Its time went into linear arithmetic: at the end of a walk, each
  thing stored has to lie in an area that the statement names, and the
  question whether a byte outside five areas, each of which may wrap
  round the end of the memory, is outside a sixth was asked with every
  fact of the walk in view. With only the one fact that it needs, every
  proof passes as before, and this question gets an answer after six
  minutes; the answer is that Lean's limit on work is reached, which is
  an end but not a no. Other wrong statements of the same kind are
  refused in seconds. The case is left out, and a tool now fails its run
  when a check does not end.
- **The same name in two places.** The tactic that closes a loop's end
  was first called `framed`, as a tactic inside the proof of `started`
  is. Lean took the new one there, and that proof failed. Checking the
  one new file would not have shown it; checking everything did.

## Repeating it

```sh
(cd ../../proofs && lake build)   # the specification and the model
./check.sh                        # checks every proof here; four minutes with six files at once
./build.sh                        # compiles and links again, writes the Lean data again
python3 tools/layouts.py          # tries wrong layouts against the proofs, twenty minutes
python3 tools/statements.py       # tries wrong statements of three functions and of the two walks, about twenty-five minutes
python3 tools/outline.py ../../target/riscv32imac-unknown-none-elf/release/check images_intact
                                  # the loops of a function of an image
python3 tools/loops.py ../../target/riscv32imac-unknown-none-elf/release/check dertos_trap KernelTrap
                                  # theorems for the loops of the kernel's entry; ten minutes, six at once
```

The times of the two tools in the middle are for one thing at a time. With `DERTOS_JOBS=n`, `check.sh`
checks n files at once, each after the files that it imports, and the two
tools try n wrong cases at once, each in a copy of what Lean made of the
real files. Both tools first try a file with nothing changed, which must
pass: Lean also rejects a file that it cannot check at all, and that is
no evidence. Nor is a check that does not end in its time: a tool says
so in its table, and its run fails. With sixteen at once on a machine with 32 threads the
three together take about five and a half minutes (327 seconds with the
functions that are passed and the two walks among the files).

`build.sh` also reads the functions of the kernel
of the system `check`, if `cargo xtask qemu riscv32-virt` has built it.

`check.sh` needs only Lean, as `proofs/` has it. `build.sh` also needs `riscv64-elf-gcc` and
a `clang` with the RISC-V back end (on macOS: `brew install
riscv64-elf-gcc llvm`). Other versions of the C compilers will give
other bytes; then the generated files under `lean/MC/Image/` change, and
whether the proofs still pass is the interesting question.
