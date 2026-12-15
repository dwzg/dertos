# Why the compiler is trusted as far as it is

Status: 2026-12-09, for Rust 1.100.0. The review of the
compiler's known faults is repeated at every change of the compiler.

## TL;DR

The proofs are about the program before the compiler makes machine code of it, and the compiler is not qualified. So the compiled core is compared with an independently written model, on each of the three kinds of processor, in more than three million cases. That finds a wrong translation of the proven code that shows in one of these cases. It does not show that the compiler is right. The compiler has 69 open reports of wrong code today. 64 concern other processors or things that the shipped code does not use. Five could concern any program, and one of those does produce wrong code with our compiler for our processors, though not with the settings that DeRTOS is built with. Those settings are now checked in every build. The compiler's own tests are run too: built from its source it passes them where they can run, and every test that fails for our targets or with our settings has a reason that is written down. The tests of its `core` library are run for the three targets under an emulator, 2789 for each, and pass with our settings. Built the default way one of them fails for RISC-V, and it led to a fault of the code generator that is there with our settings too: some multiplications wider than 32 bits by a constant give a wrong product. No program of DeRTOS has such a multiplication, and every build is now searched for one. Every kind of syntax that the shipped code uses, 149 of them, has a small test of its own that runs on every processor, or a written reason why it has none. In a kernel the scenarios take a quarter of the core's branches both ways; the comparison with the model takes four fifths both ways in its own image.

## ELI5

We wrote a recipe and proved that the recipe is right. But a cook, the compiler, turns the recipe into the meal, and cooks make mistakes. We cannot prove that the cook is perfect. So we taste the meal: three million bites, each compared with what a second, simpler recipe says it should taste like. And we read the list of mistakes that this cook is known to make, and check that none of them is in our kitchen. We also let the cook sit the cooking school's own exam again, in our kitchen, and ask about every question that goes wrong. One question showed a real mistake: on one of our three stoves this cook gets a certain kind of multiplication wrong. Our recipe has none of that kind, and every meal is now checked for it. Last, we wrote down every kind of step that our recipe uses, such as chopping, stirring and weighing, and let the cook show each one on each stove.

## The gap

A compiler for safety-related software is a tool whose fault can put a
fault into the product without anyone noticing (IEC 61508-3, 7.4.4). The
proofs in Lean and the model checks of Kani both start from what the
compiler's front end makes of the Rust code. Optimisation, code
generation and linking come after, and nothing proves them.

Three front ends read the sources, of three versions of the compiler:

| Reader | Compiler | What for |
|---|---|---|
| The build | Rust 1.100.0, with LLVM 23.1.5 | The images |
| Charon | `nightly-2026-11-25` | The Lean code that the proofs are about |
| Kani | `nightly-2026-08-21` | The model checks |

So the proofs are about the core as a slightly newer front end reads it.
That the three read the same Rust in the same way is assumed; the core
uses a small and old part of the language (`docs/coding-standard.md`),
and a difference in reading would have to pass the comparison below as
well.

ADR 0008 has the decision: an unqualified, pinned compiler, and evidence
about its output in place of a certificate.

## What stands in for a qualified compiler

1. **One version, pinned**, with the versions of every other tool
   (`tools.md`); `cargo xtask tools` fails when what is installed
   differs.
2. **Fixed settings**: optimisation for size, the whole program
   optimised as one unit, overflow checks on, no jump tables. The same
   check fails when one of them is changed, because a fault of the
   compiler that does not show with these may show with others (below).
3. **Stable Rust only** in what ships, so the same sources build with a
   qualified compiler.
4. **The compiled core against a model, on every target.** The scenario
   `selftest` runs on each of the three emulated processors and compares
   the compiled core with `dertos-model`, which was written separately
   and in another style: 3 046 903 cases, the same number on all three
   (REQ-PORT-001). Two back ends of the compiler, Arm and RISC-V, must
   give the same answers.
5. **The same comparison on two more back ends.** The tests of the
   model run on the development machine (64-bit Arm) and in hosted CI
   (x86-64; switched off since 2026-12-08, so for now this rests on the
   hosted runs up to commit `4ec56ea`, see the verification plan).
6. **Run-time errors stay errors.** With overflow checks on, a sum that
   the proofs say cannot overflow would stop the system if it did, not
   wrap.
7. **Builds repeat**: two builds give the same images, byte for byte
   (`cargo xtask reproducible`). What was tested is what ships.

## What exercises the compiled core on the targets

The core has 33 public functions. In `selftest`, on each target:

| Functions | Compared with the model |
|---|---|
| `sched::pick_next`, `timer::next_deadline`, `timer::wake_expired`, `idle::rest`, `kernel::bill`, `budget::expiry`, `kernel::step`, `kernel::consistent` | Each on every enumerated state and event |
| `kernel::syscall`, `task::store`, `task::restore` | Enumerated values |
| `config::validate`, `regions_valid`, `tasks_valid`, `channels_valid`, `stack_holds` | Every small change of a valid configuration |
| `checksum::checksum` | 65 lengths of bytes (added with this review; before, on the development machine only) |
| `sha256::sha256` | 193 messages, every length up to three blocks |
| `hmac::hmac` | 193 messages, every length up to three blocks, each with another key |
| `lms::verify` | 30 signatures that the model makes, valid and changed |
| `update::start` | 22 500 cases |
| `kernel::apply`, `kernel::decide`, `sched::most_urgent`, `budget::charge`, `budget::overdrawn`, `timer::wake_time`, `timer::span`, `checksum::with`, `sha256::with`, `sha256::finish`, `hmac::keyed`, `hmac::mac` | Not on their own: only as part of the functions above, which call them |

Besides, every scenario starts through the first stage and a kernel, so
on every run the compiled `lms::verify` and `sha256` check a real
signature and hash every image, and the compiled `validate`, `checksum`
and `step` do their work in the images that would ship.

## Which way the branches of the core go in the systems that run

The comparison above is of the `selftest` image. For the first stage and
the kernels, `cargo xtask branches` measures how far the scenarios go
(step 2 of ADR 0031). The emulator logs where each block of instructions
begins that it runs; a block ends at a branch, so two blocks one after the
other say which way the branch between them went. The compiler's line
table says which branches come from the source of the core. Every scenario
but `selftest` is run, with the three runs that the first stage must
refuse. Branches on a condition, on 2026-12-09:

| Board | Program | Branches | Both ways | One way | Not reached |
|---|---|---|---|---|---|
| mps2-an505 (Cortex-M33) | first stage | 42 | 29 | 12 | 1 |
| | fourteen kernels | 1895 | 480 | 708 | 707 |
| mps2-an386 (Cortex-M4) | first stage | 30 | 20 | 9 | 1 |
| | fourteen kernels | 2014 | 499 | 762 | 753 |
| riscv32-virt (RV32IMAC) | first stage | 47 | 30 | 15 | 2 |
| | fourteen kernels | 2693 | 592 | 840 | 1261 |

A function that is the same code in several kernels, but for where it
lies, is counted once, and what any of those kernels did with it counts.
That is seldom so: the compiler builds the core into the entry of each
kernel, and the entry differs between nearly all of them.

So in the kernels a quarter of the core's branches go both ways, and the
measurement that step 2 asks for is far from met. The reason is in the
kind of test: a scenario is one system with one kernel, and it shows that
this system behaves as its expected output says. It uses the part of the
core that its tasks need. Counted by line of the source instead, over all
kernels together, two thirds of the lines with a branch go both ways (89
of 137, 83 of 128, 99 of 146).

A branch that went one way is either a case that the scenario does not
have, or a check that cannot fail in a system that works: the core checks
every number of a task against the length of its table, and the shell
never passes a wrong one. The lists, by line and by instruction, are in
`target/branches/`.

For the `selftest` image, whose cases are enumerated, the same count
(`cargo xtask branches <board> selftest`; with the emulator's log the
image runs for about an hour) gives:

| Board | Branches of the core | Both ways | One way | Not reached |
|---|---|---|---|---|
| mps2-an505 (Cortex-M33) | 286 | 235 | 45 | 6 |
| mps2-an386 (Cortex-M4) | 274 | 226 | 42 | 6 |
| riscv32-virt (RV32IMAC) | 364 | 287 | 68 | 9 |

By line of the source 132 of 145, 132 of 144 and 147 of 158 go both ways,
and none is not reached. So the comparison
with the model comes near the measurement for its own translation of the
core, and it says nothing about a kernel, which is a translation of its
own. For the kernels the measurement shows what tests of behaviour reach,
and that is the reason for step 3 of ADR 0031.

What the count is not: on Arm an instruction that runs on a condition
without a branch is not seen. The tasks and the shell are not counted.

## The compiler's own tests

`cargo xtask compiler` builds the pinned compiler from the source of its
release (LLVM included; the source must be of the commit that the
installed compiler names), runs its test suites three times, and then the
tests of the `core` library for the three targets (next section). On
2026-12-09, for 1.100.0, on Linux for x86-64:

| Run | Suites | Passed | Failed |
|---|---|---|---|
| As the tests are, for the machine that builds | code generation, assembly, optimisation of the intermediate code, language | 901, 395, 410, 21 878 | 0 |
| The suites that only compile, for each of the three targets | code generation | 202 | 2, 2, 1 |
| | assembly | 334 | 9 |
| | optimisation of the intermediate code | 2 | 378 |
| The tests of the language, with the settings of the build | language | 21 841 | 37 |

The command fails if a test fails that `xtask/src/compiler.rs` or
`xtask/src/twins.rs` has no reason for, and its report (`target/compiler-tests/report.md`) names
every failing test under its reason:

- **1161 need the standard library**, which the three targets do not
  have: nearly all tests of the intermediate code, and nine of assembly.
- **Five on the targets expect text that these targets do not write**: a
  section of scripts for a debugger, and one word in a line of
  intermediate code. In the second the function is inlined, which is what
  the test is about.
- **Eleven with our settings expect arithmetic to wrap.** With the
  overflow checks of the build the program stops instead, as it must. Six
  of them show a known fault of the compiler with addresses of variables
  that no longer exist (rust-lang/rust#107975); the core takes no address
  as a number.
- **Twenty-five with our settings expect what a build without
  optimisation prints**: the place of a message, the sizes of types, a
  list of calls, or a refusal of code that is broken on purpose.
- **One with our settings is not understood**: a weak reference into a
  library that is linked when the program starts is empty in the
  optimised build. It is an unstable feature that DeRTOS does not use.

The reasons are from reading what each failing test printed, not from a
study of each test.

What this shows: the compiler as built from its source passes its own
tests on the machine that builds, also the 21 841 of the language with
optimisation for size, one unit, overflow checks and no jump tables; and
what it writes for the three targets is as some five hundred tests expect.

What it does not show:

- **None of these suites is run on a target.** The compiler's project has
  no way to run its suites on a processor without an operating system,
  and tests none of the three targets by running code. Tests that run are
  run for x86-64, whose back end DeRTOS does not use; they exercise the
  front end and the optimiser that all targets share. The tests of the
  `core` library, below, are what runs code made for the targets.
- **The compiler that was tested is not the compiler that is installed.**
  It is built from the same source, by another compiler, on another
  machine; whether the two are the same program is not compared.
- **One setting is missing**: the whole program as one unit at link time,
  which a test with a library of its own does not take.
- **The one test upstream that runs a program on an emulated Cortex-M**
  prints one number; the scenarios of DeRTOS do more on the same
  emulator, so it is not run.
- **No test of our own per construct of the language** yet.

## The tests of the `core` library, for the targets

The library `core` is the part of the compiler's libraries that DeRTOS
links, and it has 2794 tests of its own. They need what the targets do
not have: a harness, a heap, a way to print. So each target gets a twin.
A twin's description is the compiler's own description of the target with
Linux and the C library musl added; nothing is changed that decides which
instructions are made. The compiler that was built from source builds
`core`, the standard library and the tests for the twin, and the user
mode of QEMU runs them. Each test runs in a process of its own, because a
test that fails stops the program, as it does on a device. On 2026-12-09:

| Target | Built | Tests | Left out by the tests themselves | Passed | Failed |
|---|---|---|---|---|---|
| thumbv8m.main-none-eabi | as DeRTOS is | 2794 | 5 | 2789 | 0 |
| | the default way | 2794 | 5 | 2789 | 0 |
| thumbv7em-none-eabi | as DeRTOS is | 2794 | 5 | 2789 | 0 |
| | the default way | 2794 | 5 | 2789 | 0 |
| riscv32imac-unknown-none-elf | as DeRTOS is | 2794 | 5 | 2789 | 0 |
| | the default way | 2794 | 5 | 2788 | 1 |

"As DeRTOS is" means optimisation for size, one unit, overflow checks and
no jump tables, for the tests and for the libraries under them. "The
default way" is a release build as cargo makes it, at level 3; the `core`
that comes with the compiler, which the images link, was built at that
level.

The one failure is a fault of the compiler; "The compiler's known faults"
below has it.

What the twins are not:

- **For Arm the emulated processor is not an M-profile one.** Linux keeps
  a pointer for each thread in a register that Cortex-M does not have, so
  the user mode of the emulator runs an A-profile processor, and the C
  library is ARMv7-A code. The code under test is the Thumb-2 code that
  the compiler makes for the M-profile target; an A-profile processor
  runs those instructions as they are. An instruction that only M-profile
  has would stop a test; none did. For RISC-V the emulated processor has
  the instructions of RV32IMAC and no others.
- **A twin is another target for the compiler's front end.** Code that
  asks which system it is built for is built for Linux. `core` asks that
  in few places; the standard library and the harness, which are not what
  is tested, ask it everywhere.
- **Variables of a thread exist on the twin** and not on the target; the
  harness and the standard library use them.
- **An emulator, as everywhere here.**

## A test for every construct of the language

The suites above are the compiler's. This one is ours, and it starts from
the shipped code: `cargo xtask constructs`, part of `ci`, reads every
source file of what runs on a device (the core, the kernel, the first
stage, the architecture crates, the library of the tasks, and the boards
with their tasks) with a parser and lists the kinds of syntax in it:
each operator, each form of expression, pattern, type and item, each
primitive type by name, each derived trait, attribute and macro. Today
that is 149 kinds.

- **120 have a test.** `crates/dertos-constructs` has a table with a row
  for each: the kind, the section of the language specification that says
  what it means, and a function without unsafe code that uses it and
  compares the result with what the section says. Values pass through
  `core::hint::black_box`, so the compiler must make code for the
  construct. The check fails if a kind in the shipped code has no row, if
  a row names a kind that the code no longer uses, if the function of a
  row does not contain its kind, or if a test fails.
- **They run where the code runs.** The `selftest` image runs all of them
  first, on each of the three emulated processors and on the board, built
  by the installed compiler with the settings of every system. They also
  run on the development machine.
- **29 have a reason instead** (`ELSEWHERE` in `xtask/src/constructs.rs`):
  unsafe code and assembly, which the scenarios, Miri and Kani exercise;
  how a program starts and stops; what only decides which code is built
  or what a name means; instructions for warnings; three macros of
  DeRTOS.
- **`cargo xtask deep` plants three faults:** a row taken away, a row that
  names the wrong function, and a test that expects a wrong result.

The integer types get more than one use: for each of `u8`, `u16`, `u32`,
`u64` and `usize` one test goes to the ends of the range, and multiplies
and divides by a constant and by a value that the compiler cannot know,
which it translates differently; for `u64`, which is wider than a
register of all three processors, also the carry between the halves.

The specification is the FLS (<https://rust-lang.github.io/fls/>), as
built from its commit `bca860e8`, which says of itself that it describes
Rust 1.99.0; the pinned compiler is 1.100.0. Its headings carry numbers
and no lasting identifier, so a row names a section by number.
`target/constructs.md` is the whole table.

What this is not:

- **By syntax, not by meaning.** `+` is one kind whatever is added. The
  tests of the integer types and the tests of `core` above stand for the
  types; a method of the library is not a construct and is covered there.
- **One use is not every use.** A test shows that the construct works in
  the form and with the values of the test.
- **Inside the definition of a macro nothing is read.** A use of a macro
  is read where what it is given reads as expressions.

## What this does not show

- **Only the cases that run.** A wrong translation that shows for no
  enumerated case passes. The enumeration is of small tables and of
  chosen values, not of all.
- **`selftest` is not the kernel.** The whole program is optimised as
  one unit, so the core inside the `selftest` image and the core inside
  a kernel image or the first stage are translated separately and can
  differ. The kernel images are exercised by the scenarios, the seeded
  faults and the injected bit changes, with expected outputs; that is a
  test of behaviour, not a comparison with a model case by case.
- **The shell has no model.** What the compiler makes of the unsafe
  layer, and the assembly, is shown by the scenarios on three
  processors, by `cargo xtask deep` and by `cargo xtask inject`.
- **The model is compiled by the same compiler.** A fault that changed
  both in the same way would hide. They are written differently, and
  the comparison runs on four back ends.
- **An emulator, not a chip, in the checks.** QEMU executes the
  instructions. On a real Cortex-M33 the same comparison has passed, run by
  hand (ADR 0032); the other two targets have no real processor yet.
- **Kani says nothing about machine code.** Like the proofs, it works
  on the program before the back end.

## The compiler's known faults

Reviewed on 2026-12-08: the 69 open issues of `rust-lang/rust` with the
label `I-miscompile`. Each was sorted by what it needs to occur, and
those that nothing rules out were tried.

| Group | Issues | Why it does or does not concern DeRTOS |
|---|---|---|
| Another processor, operating system or calling convention | 25 | The images are for Thumb-2 and RV32IMAC without an operating system, and call no code in another language |
| An unstable feature or flag, or another back end | 11 | Shipped code is stable Rust, built with LLVM and without `-Z` flags |
| A part of the language that the shipped code does not use | 10 | Searched for: no 128-bit integers, no floating point (the targets are soft-float, and no assembly names a floating-point register), no `dyn`, no `async`, no procedural macros, no heap, no unwinding, no variadic functions, no `#[track_caller]`, no constant in a generic function that depends on a `where` clause, no array of gigabytes on a stack, no read of a variable that was never given a value, no comparison of pointers with each other |
| Unsafe code of a particular kind: unions, pointers made from integers and compared or turned back, statics whose addresses are compared, references and raw pointers to one value side by side | 18 | The core, the kernel, the first stage and the tasks have no unsafe code. The architecture and board crates were searched: their pointers are constant addresses of device registers, used for volatile reads and writes, and the addresses of task memory; no union, and no comparison of pointers but one check for a null pointer in the board crate. A search, not a proof |
| Ordinary safe code | 5 | Nothing rules them out. See below |

The five:

| Issue | What | Tried with the pinned compiler |
|---|---|---|
| #153222 | LLVM takes a loop that never ends for one that returns | **Reproduces for all three targets** at optimisation levels 1, 2 and 3 when overflow checks are off: the function becomes "return 0". Not with the settings of DeRTOS (level `s`, overflow checks on), and not at `s` or `z` with either setting: there the code is the loop. Marked as fixed in LLVM upstream; not yet in this compiler |
| #165528 | A `match` in a loop takes the wrong arm at level 2 (jump threading) | Does not reproduce on the development machine at any level. Not tried on the targets |
| #164295 | A loop counter is off by one after a vectorised loop | Does not reproduce on the development machine at any level. The targets have no vector unit. Not tried on the targets |
| #149429 | A wrong simplification in LLVM (`instcombine`) | The example needs an unstable feature to be written, so it could not be tried. The pass runs at level `s` too |
| #149294 | A wrong split of a structure into its parts in LLVM (`sroa`) | As above |

What follows from this:

- The pinned compiler has at least two faults that turn correct, safe
  Rust into wrong code for our processors: this one, and the one found
  here (next section). That it does not show
  with our settings is an observation about one example, not a property
  of the settings. This is the case that the comparison on the targets
  is for, and it is why the settings are checked.
- In the example of #153222 the fault needs a loop that never ends, and
  every loop of the core is proven to end. Whether the fault needs that
  in general is not known here, so this is a comfort and not an
  argument.
- Two of the five could not be tried. For them there is the comparison
  on the targets and nothing else.

### A fault that the tests of `core` found

Found on 2026-12-09, by the one failing test above. Not found among the
reports of LLVM or of the compiler in one search. Not reported.

- **What.** For RV32, LLVM 23.1.5 makes wrong code of some
  multiplications wider than 32 bits by a constant: part of the constant
  is lost. `x * (2^63 + 2^11)` on 64 bits comes out as `x * 2^11`.
- **When.** The multiplication must reach the code generator as one by a
  constant, and the pass "constant hoisting" must move the constant out
  of its place, which it was seen to do when the constant is used twice.
  Constants of two set bits and `2^63 + 3` were seen to go wrong; one
  without such a shape was right. With hoisting switched off all cases
  are right. The code generator is wrong at its levels 1 to 3 and right
  at 0. The cause inside LLVM is not found.
- **Where not.** The same code for Arm is right. A multiplication that is
  checked for overflow, which is what `*` is in a build of DeRTOS, has
  another form and was right; `wrapping_mul` has the form that goes wrong.
- **It is there with the settings of DeRTOS.** With such a multiplication
  planted in the function that prints numbers, the scenarios print 2048
  on the RISC-V board where the Cortex-M33 board prints
  9 223 372 036 854 777 856.
- **DeRTOS has no such multiplication.** `cargo xtask hoisted`, part of
  `cargo xtask ci`, asks the code generator for the code of every program
  and library for the RISC-V board after that pass, and fails on a
  multiplication wider than 32 bits by a constant that the pass moved: 73
  files, none. The search is wider than the fault as it was seen, because
  the cause is not known; for the same reason it may be too narrow. A
  planted multiplication must make it fail (`cargo xtask deep`).
- **The `core` that the images link was built upstream** at level 3, so
  its code is not what this build made. What of it the images take is
  optimised again with the whole program and is among the 73 files; the
  routines for division and for copying memory are not.

The case, 17 lines of LLVM's code, is in `xtask/src/hoisted.rs`. This is
the kind of fault that the comparison on the targets is for, and it would
have found it only in a case that it enumerates.

## Changing the compiler

1. Change `rust-toolchain.toml` and `tools.md` in a change of their own.
2. `cargo xtask ci`, `cargo xtask deep` and `cargo xtask inject`. The
   comparison on the targets, the stack bound, the image sizes and the
   repeatable build are all part of them.
3. Repeat the review: list the open issues with the label
   `I-miscompile`, sort them as above, try those of the last group with
   the settings of `Cargo.toml` for the three targets, and replace the
   two tables. Search the shipped crates again for what the third and
   fourth group name.
4. A setting of `SETTINGS` in `xtask/src/assurance.rs` changes only with
   this review repeated for the new value.
5. `cargo xtask compiler`, on a Linux machine with a C++ compiler, CMake,
   Ninja, Python, clang and the headers of GLib, and 20 GiB of disk; half
   an hour the first time. A test that fails and has no reason in
   `xtask/src/compiler.rs` or `xtask/src/twins.rs` is looked at, and gets
   a reason or stops the change. Replace the two tables above.
6. Try the case of `xtask/src/hoisted.rs` with the new code generator.
   While it goes wrong the search stays; when it is right, the search,
   its seeded fault and the reason for the failing test go.
7. `cargo xtask branches`, and replace its table.
8. `cargo xtask constructs` is part of `ci`. Look whether the FLS has a
   version for the new compiler, and compare the sections of the table.

A new version of Charon or Kani brings a new front end; for them the
check is that the proofs and the model checks still pass.

## A product that needs a qualified compiler

It builds the same sources with a qualified toolchain (Ferrocene follows
stable Rust) and repeats `cargo xtask ci`. Nothing in the code stands in
the way. The qualification covers particular versions and targets, and
only part of the standard library; `cargo xtask core-surface` lists what
the core uses of it.

A qualified compiler is not a proven one. The comparison on the targets
stays worth running.

ADR 0033 keeps that possible. `cargo xtask qualifiable` builds every
program of the two Arm boards and of the device with Rust 1.97.0, from
which Ferrocene 26.08 is made. Ferrocene qualifies the Cortex-M33's
target only from release 26.11.0 on (made from Rust 1.98 and 1.99), and
no 32-bit RISC-V target; moving the check to that Rust is open (ADR 0033).

What the Arm programs use of the library, compared with what Ferrocene
certifies: `cargo xtask certified`, part of `ci`. It reads the name of
every function in LLVM's code of every program for the Arm boards but
`selftest` (which carries the reference model and does not ship),
inlined or not, and fails on a function of `core` that is not in
`xtask/ferrocene-core.txt`, Ferrocene's list of the certified part of
`core` for the release that `cargo xtask qualifiable` builds with (Rust
1.97), with generic arguments taken away on both sides. The list is the
file `ferrocene/doc/symbol-report.csv` of the branch `release/1.97` of
Ferrocene's open repository; `cargo xtask certified-list <file>` writes
it anew from a copy of that file, and the check fails if it is the list
of another release than that of `FERROCENE_RUST`. Two planted faults in
`deep` must make the check fail.

The first comparison, on 2026-12-13, found 23 of about 460 kinds of
function outside the list. All are gone, by plain loops and calls in
their place:

- iterator adapters (`flatten` and `flat_map`, and `fuse` under them),
  in the kernel's earliest wake-up time and in an example task;
- the pointer methods `read_volatile` and `write_volatile`, of which only
  the functions `core::ptr::read_volatile` and `write_volatile` are
  certified: the drivers of the boards and of the Cortex-M shell call
  those now;
- `as_ptr_range` and `last_chunk_mut`, in the frame of a task that
  starts;
- a range that includes its end, in the example tasks;
- the division of 64-bit numbers, which the compiler takes from
  `compiler_builtins`: printing a number subtracts powers of ten, and
  turning ticks into milliseconds is a long division one bit at a time.

That comparison was with the list of Ferrocene's development branch (for
Rust 1.102). Against the list of the release, `core::hint::black_box` was
outside as well, in three test tasks of the scenario `isolation`; they do
without it now.

Two exceptions are named in the check: `core::hint::spin_loop` and the
instruction behind it, `yield`, which the user of Ferrocene verifies in
any case. Of `compiler_builtins` the programs keep what copies, fills and
compares memory (`memcpy`, `memset`, `memcmp` and the forms that Arm's
calling convention names): the compiler calls them for every copy of a
larger value, and no list of Ferrocene names them. Whether Ferrocene's
qualification covers them is a question for Ferrous Systems; until it is
answered they are verified by the product. The list comes from the
release branch, which may have moved a little since the release was
made: the compiler's own lint `ferrocene::unvalidated` is the final word
when a product builds with Ferrocene.

## What comes next

ADR 0031: DeRTOS qualifies its tools for its own use. This document
is part of a qualification plan and a tool manual (step 1). Of step 2
the compiler's own tests, the tests of the `core` library for the three
targets, the count of branches and a test for each construct of the
language that the shipped code uses are here. Open are the cause of the
fault found, and that the compiler built from source is not compared
with the installed one. For the proven core the machine code
itself is to be checked, so that the compiler need not be believed (step
3, research; stopped for now).
