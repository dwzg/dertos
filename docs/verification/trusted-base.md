# Trusted base

## TL;DR

What DeRTOS relies on without proving it: Lean's proof checker, the translation from Rust to Lean, the specifications, the compiler, the shell, Kani, the hardware and QEMU. For each there is something that limits the risk.

## ELI5

Even a proof stands on something, the way a ladder stands on a floor. This is the list of floors we stand on, and why we think each of them holds.

## What is trusted, and why that is acceptable

A proof is only as good as what it rests on. This is everything DeRTOS
trusts rather than proves, and what limits the risk in each case.

| Trusted | Why it matters | What limits the risk |
|---|---|---|
| Lean 4 proof kernel | Accepts or rejects every proof | Small, widely scrutinised; axiom audit in every build, itself tested with a planted gap and a planted axiom |
| Charon and Aeneas | The proofs are about their translation of the Rust code, not the Rust code itself | Pinned commit; the generated Lean is checked in and reviewable; the compiled core is compared with an independent reference model (`dertos-model`) by model checking, by enumeration and on random inputs |
| The specifications in `proofs/DeRTOS/Spec/` | A proof against a wrong specification proves the wrong thing | Kept short; the build refuses one that uses a function of the generated code; traced to requirements, and read against them by readers who did not write them (`proof-audit.md`). The specifications of the checksum and of SHA-256 are also evaluated in Lean on a published example each |
| `rustc` and LLVM | Compile the proven source to machine code | Pinned version; overflow checks kept on in release builds; the `selftest` scenario compares the compiled core with the reference model on each of the three targets; builds are repeatable (ADR 0008). One known fault of this compiler gives wrong code for the three targets, though not with the settings of the build, which `cargo xtask tools` now guards; what the comparison shows and does not, and the review of the known faults: `compiler.md`. ADR 0031 plans to qualify it for this use, and to take it out of this table for the core |
| The shell (unsafe Rust and assembly) | Executes the core's decisions | Kept minimal and free of decisions; pure computations moved out of it and model-checked; the same scenario must give the same trace on three architectures; faults seeded in it (`cargo xtask deep`) must make a scenario fail |
| Kani and CBMC | Their verdict on the shell is accepted | Used alongside tests, not instead of them |
| The build-time configuration generator (`dertos-config`) | Produces the static tables and the kernel's share of the RAM for the linker | Whether the tables keep tasks apart is not left to it: the proven validator decides, at build time and again at boot (REQ-CFG-004). Trusted for the rest: that the regions lie in memory that exists, and that what it tells the linker for the kernel and for each task matches their regions. A task that is linked outside its regions faults at its first instruction. Small, tested, and seeded with faults (`cargo xtask deep`); its output is a short file a reviewer can read |
| The disassembler (`llvm-objdump`) and the check that reads it (`cargo xtask stack`) | The bound on the kernel's stack is read from what the disassembler prints: by how much each function lowers the stack pointer and where its instructions lead | An instruction that the check does not know is refused, not skipped; the check is tested with planted faults; the stack that a run uses in the emulator is compared with the bound, which is tight enough that a missed instruction would show (ADR 0025) |
| The build step that writes the trailers (`cargo xtask`, with `llvm-objcopy`) | Decides which bytes are the image, and writes their length and checksum into the program | A wrong trailer keeps a system from starting, and every scenario starts only if the kernel finds every image intact; it cannot make an image that has changed in flash pass |
| The first stage (`first` of a board, around `dertos-boot`) | Decides whether a system starts and which of two; nothing checks it, and whoever can replace it or the words that it keeps decides instead | Its decisions, the signature, the hashes and which system starts, are the proven functions of the core; the rest is some hundred lines without unsafe code, tested with seeded faults, and the board's reading of flash, its reading and writing of a few words, and its jump into the kernel. Every scenario starts through it on three architectures, and tampered systems must be refused. That it cannot be overwritten is for locked flash on a real board (ADR 0029) |
| The tool that signs and the keeping of the key (`dertos_config::release`, `cargo xtask`) | Whoever has the private key, or two signatures of one leaf, signs what he likes | A leaf is counted off in the key file, on the disk, before a signature leaves the tool (REQ-BOOT-004). The key of the emulated boards is public on purpose. A real key is kept by whoever releases a product, in a hardware module (ADR 0029) |
| Hardware and its documentation | The shell is written against the manuals | Every scenario but the one that writes flash runs on one real chip, an STM32U575 (ADR 0032); the other two architectures have no real board |
| QEMU | It stands in for the hardware in every check of `cargo xtask ci`, including the three memory protection units; the run on the real board is done by hand (ADR 0032) | Three machine models of two unrelated architectures would have to be wrong in the same way. The register encodings are also model-checked against the manuals, independently of QEMU. Not shown by QEMU: region registers that hold something after reset, and RISC-V protection coarser than 8 bytes; the real board has shown the ARMv8-M unit only |

Assumptions made inside proofs are listed in `assumptions.md`.
