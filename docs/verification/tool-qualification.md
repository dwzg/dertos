# Tool qualification

Step 1 of ADR 0031: every tool with its class, what its faults can do,
what catches them, and where it comes from. The constraints of use at the
end are the tool manual.

## TL;DR

Every tool that the project uses is sorted by what a fault of it can do: put a fault into the image, fail to find one, or neither. Nine put their output into the image; for each, this document says what specifies it, how it can fail, and what catches that. Tools that only check are themselves tested with planted faults. Eleven gaps are named, each with the step that closes it: the largest are that the compiler and the linker are believed, not checked (steps 2 and 3 of ADR 0031), that downloaded proof libraries are not checked again, and that nothing yet shows that two unrelated machines build the same images.

## ELI5

A carpenter's work is only as good as the tools. So we list every tool, ask "what goes wrong if this one is off?", and write down how we would notice. A saw that cuts crooked spoils the table; a ruler that measures wrong lets a crooked table pass. We treat the two kinds differently, and we say plainly where we would not notice yet.

## What the standards ask

From memory of the standards, as in ADR 0031; the texts are not in the
repository, and no clause is called met here before it is read against
them (gap G1).

- IEC 61508-3, clause 7.4.4, asks for every tool that supports the
  development: a class by what its fault can do, and for the tools whose
  fault can reach the product a specification or manual, an assessment
  of how it can fail, and either evidence that it does what is specified
  or measures that catch what its faults cause. IEC 61508-4 names the
  classes T3 (its output becomes part of the executable code), T2 (it
  checks, and can fail to find a fault) and T1 (neither).
- IEC 62443-4-1 asks that the tools are the ones they are thought to be:
  from a controlled source, checked when they are fetched, in a
  protected environment.

## The classes

| Class | A fault of the tool can | In IEC 61508-4 |
|---|---|---|
| First | put a fault into the image | T3 |
| Second | fail to find a fault that is there | T2 |
| Third | do neither | T1 |

A tool of the first class needs an argument of its own. A tool of the
second class needs evidence that it finds what it is used to find. For
the third class the row in the table is all.

Versions are in `tools.md`; `cargo xtask tools` fails when what is
installed is another version.

## First class: the output ends up in the image

Nothing of another project is linked into an image except the `core`
library and the compiler's support routines, which come with the
compiler. Every other crate in an image is of this repository
(`cargo xtask deny` checks the sources of dependencies; the three
dependencies from outside, `serde`, `toml` and `syn`, are used on the
development machine only).

| Tool | What specifies it | How it can fail | What catches it today | Gap |
|---|---|---|---|---|
| `rustc` with LLVM, for the three targets | The Rust reference and the language specification (FLS); the calling conventions of Arm and RISC-V; the processor manuals | Wrong machine code; a check left out (overflow, bounds); a layout of data other than the code assumes | `selftest` compares the compiled core with the reference model on every target (3 046 903 cases); every scenario gives one expected output on three processors of two architectures; overflow checks stay on; the review of the compiler's known faults (`compiler.md`) | G2, G3 |
| The `core` library and the compiler's support routines, as shipped with the compiler | The documentation of `core` | A wrong routine (copying memory, division on a processor without one, an arithmetic helper) | As the row above; `cargo xtask core-surface` keeps what the proven core uses of `core` to a short list | G2, G3 |
| The linker (`rust-lld`) with the linker scripts of the boards and the generated `memory.x` | The ELF format; the scripts | A section at a wrong address or left out; a wrong address written into an instruction; bytes that no source asked for | A task linked outside its regions faults at its first instruction; the kernel checks the checksum of every image; `cargo xtask size` and `stack` read the linked programs; the scenarios | G3 |
| `cargo` and the build scripts of the boards | The manifests and `.cargo/config.toml` | Other settings than written; an old result used again; a build script that gives the linker the wrong script | `cargo xtask tools` checks the settings as written; `cargo xtask reproducible` builds a second time from nothing and compares every image | G3 |
| `llvm-objcopy`, as `cargo xtask` uses it | Its manual | Wrong bytes taken as the image, or the trailer written to a wrong place | A wrong trailer keeps a system from starting; the first stage compares every image with its signed digest | G3 |
| The generator (`dertos-config`): tables, layout, `memory.x` | `system.toml` and the requirements `REQ-CFG-*` | Tables that do not say what the description says; a layout that does not fit the machine | The proven validator refuses tables that do not keep tasks apart, at build time and again at boot; tests and planted faults; the output is a short file that can be read | G4 |
| `cargo xtask`: trailers, the list of digests, the signature (`dertos_config::release`) | ADR 0022, ADR 0029, RFC 8554 | A wrong checksum, digest or signature; a one-time key used twice | A wrong checksum, digest or signature keeps a system from starting (kernel and first stage check with the proven functions); the key file counts a leaf off on the disk before a signature leaves the tool (REQ-BOOT-004) | G4 |
| The compiler for the development machine, which builds the generator and `cargo xtask` | As the first row | A generator that is wrong on one kind of machine | Whatever catches the generator; the hosted checks run on another processor and another system than the development machine | G6 |
| `rustfmt` | Its style guide | A change of meaning while changing layout | Everything is compiled, proven and tested after formatting, and the formatted text is what is reviewed | none |

G3 is the gap that step 3 of ADR 0031 is for. Once the bytes of an image
are proven against the model in Lean, the first five rows leave this
table for the proven part, and the faults of those tools become failed
proofs.

## Second class: can fail to find a fault

The evidence for a checking tool is that it finds faults that are
planted. `cargo xtask deep` plants them and fails if one is not found:
3 in the proofs (a gap, an axiom, a specification that uses generated
code), 57 in the shell and the build that the scenarios must catch, 2 for
the stack bound, 1 for the search for the compiler's known fault, 3 for the tests of the
constructs of the language, 3 for
the injection of changed bits, and every mutant
that `cargo-mutants` makes of the code (1024 caught, none missed, on
2026-12-08). `cargo xtask seeds` checks in every run that each planted
fault still applies to the code.

| Tool | Used to show | How it can fail | What limits that | Gap |
|---|---|---|---|---|
| Lean 4 (its kernel) | Every theorem | Accept a wrong proof | Small and widely examined; the audit of axioms in every build; planted gap and planted axiom | G5 |
| Mathlib and the Aeneas library for Lean | Lemmas that the proofs use | A wrong theorem in a library; Mathlib is downloaded already compiled | Pinned commits; the audit lists the axioms of every theorem of this project, through the libraries | G5 |
| Charon and Aeneas | That the proofs are about the Rust code | Lean code that does not mean what the Rust code means | Pinned commit; the generated code is in the repository and read; the compiled core is compared with the reference model, which no tool made from it | G3, G7 |
| Kani with CBMC and its solver | Properties of the shell's computations, and that the core and the model agree | Report a property that does not hold | Used beside tests and the comparison on the boards, not instead; bounds and assumptions of every harness are listed in `proof-audit.md` | none |
| Miri | That the tests of the host do nothing undefined | Miss it | The code under test has no unsafe code but for listed exceptions (`cargo xtask tasks`) | none |
| QEMU | Everything about the shell, on three machines | Behave as no processor does, or forgive what a processor does not | Three machines of two architectures give one output; register encodings are model-checked against the manuals; one real chip, by hand (ADR 0032) | none here |
| probe-rs and the debug probe of the board | The scenarios on the real chip (`cargo xtask board`) | Write other bytes to flash than it was given; pass on other text than the program printed | The first stage and the kernel check the signature, the SHA-256 and the checksum of every image on the device at every start; the text is compared with what three emulators print | none |
| `llvm-objdump` and `cargo xtask stack` | The bound of the kernel's stack | Miss an instruction that moves the stack pointer | An unknown instruction is refused; planted faults; the stack that a run used is compared with the bound | none |
| `llc` and `cargo xtask hoisted` | The search for a multiplication that the pinned compiler makes wrong code of for RISC-V (`compiler.md`) | Miss one: the cause of the fault is not known, so the form searched for may be too narrow | The case that shows the fault must be found before every search; a planted fault | G2 |
| `cargo xtask constructs` and the parser `syn` | The list of the kinds of syntax in the shipped code, each with a test (`compiler.md`) | Miss a kind: nothing is read inside the definition of a macro, and a kind is syntax, not meaning | Three planted faults; the tests run on every board in `selftest` | G2 |
| The checks of `cargo xtask` (trace, tasks, documents, size, reproducible, tools, core-surface, inject) | What each is named for | Pass when it should fail | Unit tests; planted faults for those in `deep` | G8 |
| The test harness of Rust, `cargo-llvm-cov`, `cargo-mutants` | That tests ran, what they covered, that they would notice a change | Report a test that did not run | Three views of the same tests; a lower bound on coverage fails the build | none |
| `clippy`, `cargo-deny` | Style, and the licences, advisories and sources of dependencies | Miss one | Not the only evidence for anything | none |
| The hosted checks (GitHub Actions, the container of `ci/Containerfile`) | That the checks pass on a second machine | Show a pass that was none | The same command runs on the development machine | G9 |

## Third class

`git`, the editor, `rustdoc`, `gh`, `rustup`, `elan`, `opam`, Homebrew.
The last four fetch other tools; what that means is the next section.

## Where the tools come from

What is written here about how a fetching tool checks a download is how
that tool documents it. This project has not tested that a changed
download is refused (gap G10).

| Tool | Source | Fixed by | Checked when fetched |
|---|---|---|---|
| Rust 1.100.0 and the nightly for Miri, with `core`, `rust-lld`, the LLVM tools | The Rust project's server, through `rustup` | Version in `rust-toolchain.toml` | `rustup` compares each part with the digest in the release's list, which it fetches from the same server |
| Lean 4.36.0 | The Lean project's releases, through `elan` | `proofs/lean-toolchain` | Not examined |
| Mathlib, the Aeneas library | Their repositories; compiled files from Mathlib's cache | Commit in `proofs/lake-manifest.json` | The source by its commit; the compiled files not (G5) |
| Aeneas and Charon | Their repositories, built from source | Commit (`tools.md`) | By the commit. The OCaml packages they are built with are whatever `opam` chooses on that day (G7) |
| Kani 0.68.0 with CBMC | crates.io, and a bundle that `cargo kani setup` fetches | Version; `--locked` | The crate by the digest of crates.io; the bundle not examined |
| `cargo-deny`, `cargo-llvm-cov`, `cargo-mutants` | crates.io | Version; `--locked` | By the digest of crates.io |
| QEMU 11.1.4 | Homebrew on the development machine; the source release in the container | Version | Homebrew compares with the digest in its formula; the container does not compare (G9) |
| `serde`, `toml` and what they need | crates.io | `Cargo.lock` with digests | By the digest in `Cargo.lock`; `cargo xtask deny` refuses any other source |

After the fetch, `cargo xtask tools` compares versions, not bytes. No
check says that the compiler on the disk is still the one that was
fetched (G10).

The environment is the development machine and the hosted runner (which
is switched off since 2026-12-08, see the verification plan; until it or
another second machine runs the checks, there is one environment). That
they are protected is not something the repository can show; a product
that is built from DeRTOS builds it in its own protected environment
and answers for that itself.

### Two unrelated machines, the same images

Shown in part, by hand (G6). `cargo xtask reproducible` shows that one
machine builds the same images twice from nothing. If two unrelated
machines agree byte for byte, a compiler that was tampered with on one of
them, or a fault of the compiler that depends on the machine it runs on,
shows as a difference.

On 2026-12-08 the bytes that are loaded were compared for one commit
(`c869cff`), built on the development machine (arm64, macOS) and on a
second machine (x86-64, Linux, in the container): all 124 linked programs
of the three emulated boards.

- 114 are the same byte for byte.
- 10 differ: five tasks, each on the Cortex-M4 and on the RISC-V board. In
  the one that was looked at, the functions are the same, with the same
  sizes, and two functions of `dertos-user` lie in the other order.
- The cause is in the names. The compiler gives every crate a name with a
  hash, and the hash depends on the machine that the compiler runs on: on
  one machine a build in another directory gives the same names and the
  same bytes, on the other machine other names. The linker's order of
  functions follows the names.

So a kernel image, a first stage and most tasks are the same from both
machines, and the rest is the same code in another order. That is no
fault, but it is not the same image: what was tested is what ships only
if both come from one kind of machine. The container is that machine for
a product. Nothing compares the builds in every run yet, and the files
with their debug information differ throughout.

## Gaps

| Gap | What is missing | Closed by |
|---|---|---|
| G1 | The clauses named here are from memory | Reading them against the texts, when they are at hand |
| G2 | No evidence about the compiler but the project's own code | Step 2 of ADR 0031: the compiler's and `core`'s own tests on the three targets with these settings; tests per language construct; branch coverage of the core's machine code. Done on 2026-12-09: the compiler's suites, with a reason for every failing test, and `core`'s tests for a Linux twin of each target under an emulator (`cargo xtask compiler`: 2789 pass with these settings on each); the count of branches (`cargo xtask branches`: a quarter both ways in a kernel). The tests of `core` found a fault of the code generator for RISC-V that is there with these settings; no program of DeRTOS has what it needs, and `cargo xtask hoisted` searches every build. Since 2026-12-09 every kind of syntax in the shipped code has a test on every board or a reason for none (`cargo xtask constructs`: 149 kinds, 120 tests). Step 2 is done as far as it was planned. Open: the cause of that fault; the compiler built from source is not compared with the installed one (`compiler.md`) |
| G3 | Compiler, linker, `cargo`, `llvm-objcopy` and the translation to Lean are believed | Step 3 of ADR 0031: the bytes of the image proven against the model |
| G4 | The generator and the image tools are tested, not proven; a fault that the validator and the start-up checks do not see would pass (a region in memory that does not exist on a real chip) | Step 3 for what is in the image; the hardware phase for the layout of a real board |
| G5 | Compiled library files for Lean come from a cache and are used as they are; a changed file could carry a false theorem | Check the proofs again from an export with a second checker, or build the libraries from source at each change of version; to be decided |
| G6 | The images of two unrelated machines were compared once, by hand: 114 of 124 are the same, 10 have two functions in the other order | A digest of the loaded bytes of every image from `cargo xtask reproducible`, compared between the machines in every run; names of crates that do not depend on the machine, or one kind of machine named as the one that builds |
| G7 | The OCaml packages that Aeneas and Charon are built with are not fixed | Keep the list that `opam` writes of a switch, and build from it |
| G8 | Not every check of `cargo xtask` has a planted fault (`documents`, `tools`' reading of versions, `deny`'s configuration) | A planted fault each, in `deep` |
| G9 | The container starts from an image named by a tag, installs packages of the day, and runs install scripts fetched at build time, one of them from a branch | Name the image by digest, the scripts by commit and digest |
| G10 | That a changed download is refused is taken from the tools' documentation; nothing compares installed tools with published digests later | Record the digests of the compiler, the linker and the LLVM tools in `tools.md`; `cargo xtask tools` compares |
| G11 | `cargo-deny` finds a version that its authors have withdrawn only in the index of crates.io as the machine last read it. On 2026-12-09 the same `Cargo.lock` passed on one machine and failed on another, hours after `serde` 1.0.229 had been withdrawn; the first machine refused it too once it had read the index anew | `cargo xtask deny` reads the index anew before it checks, and fails if it cannot |

## Tool manual: the constraints of use

The evidence above holds for this use and no other.

- **Versions**: those of `tools.md`. A change of one is a change of its
  own, with everything in "What to repeat" below.
- **Settings of the compiler**: optimisation for size, the whole program
  as one unit, overflow checks on, no jump tables. One known fault of
  this compiler gives wrong code with other settings (`compiler.md`).
  `cargo xtask tools` fails when one is changed.
- **Targets**: `thumbv8m.main-none-eabi`, `thumbv7em-none-eabi`,
  `riscv32imac-unknown-none-elf`. Nothing here speaks for another.
- **Language**: the part of Rust that `coding-standard.md` allows. The
  proven core is safe Rust without dependencies in the part that Aeneas
  translates; tasks and what they link have no unsafe code
  (`cargo xtask tasks`); no unstable feature in anything that ships.
- **Images** are built by `cargo xtask` only: it builds, writes the
  trailers, the list and the signature. An image that was built another
  way has none of the evidence.
- **The generated Lean code** is never edited; `cargo xtask
  extract-check` fails when it is not what the tools produce.
- **A proof** uses no axiom but the three of Lean's logic; the build
  fails otherwise.

### What to repeat at a change

| Changed | Repeat |
|---|---|
| The compiler | `cargo xtask ci` and `deep`; the review of its known faults (`compiler.md`); from step 2 on, its test suite on the three targets |
| A setting of the compiler | As a change of the compiler, and the reason in `compiler.md` |
| Charon or Aeneas | `cargo xtask extract`, a reading of what changed in the generated code, all proofs |
| Lean or a library | All proofs and the audit |
| Kani | Every harness; `deep` |
| QEMU | Every scenario on every board; `cargo xtask inject` |
| Any other tool of the tables | `cargo xtask ci`; `deep` if it is a check that has planted faults |
