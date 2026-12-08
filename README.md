# DeRTOS

DeRTOS (Dennis' RTOS) is a real-time operating system for industrial sensors,
written in Rust and formally verified from the first line of kernel code. It
is built for low energy consumption, functional safety and cyber security,
using only open-source tools.

**Status: Phase 3 (communication between tasks) is complete. Of Phase 4
(energy) the decision how deep to sleep is built and proven, and of
Phase 5 (safety mechanisms) time budgets, waiting with a time limit, the
checksum of every image at start-up, faults injected into running systems,
a second copy of what the kernel keeps, a bound on the kernel's stack and
checks that are repeated while the system runs; of Phase 6 (security) a
first stage that starts only a signed system and, after an update, no
older one; of Phase 8 (assurance) a first proof audit, safety manual and
assurance case; a real board and measurements come later.** DeRTOS boots on three emulated boards and schedules
unprivileged tasks by priority and time, without a periodic tick. A system
is generated from a description of its tasks; the check that the result
keeps tasks apart is proven and runs again at boot, and memory protection
enforces it on all three architectures: a task that reaches outside its
own memory is stopped. Each task is a program of its own, with its own
piece of flash: it cannot read the kernel's code or another task's, and
it is written without unsafe code. Tasks send each other small messages
and wait for the answer. Who may send to whom is part of the description:
only to a more urgent task, which is proven to rule out tasks that wait
for each other, and a task whose partner has been stopped continues with
an error. In any direction that the description allows, a task can
notify another without waiting. A task can be given a device of the
machine: only it reaches the registers of the device, and the interrupt of
the device reaches it as a notification. What a fault of a task means is
part of the description too: only the task stops, the system goes to its
safe state, or a supervisor task is told and may restart it; no fault
and no restart reaches a more critical task. While no task runs, the kernel
chooses the deepest sleep state that the waiting tasks allow and from
which the processor is awake in time for the next one; the emulated
boards show the choice and save nothing. A task can be given a time
budget: one that still runs when it has used it up is stopped, as for any
other fault. A task can wait for a message until a time, and so keep a
deadline or notice that another task has fallen silent. Before the first
task runs, the kernel checks a checksum of its own image and of every
task's, and does not start a system whose program has changed in flash;
a system can have the kernel repeat that check, and one of the registers
it keeps of every task, at a time between two checks that its description
names.
At every entry the kernel checks that its own state
is one the proofs say is possible, and halts if a hardware fault has
changed it. The most stack that the kernel can use is read from every
image and fits the memory it has. The core computes SHA-256 and checks
LMS signatures (RFC 8554), both proven against their standards. With
them a first stage, the program that runs at reset, starts the kernel
only if a list of the images of the system is signed and every image is
the one listed; on the emulated boards its key is a public test key, and
nothing protects the first stage itself yet. A device has two places for
a system, and a system has a version. Which of two systems the first
stage starts when a device is updated, so that an old one never comes
back and a power failure never leaves a device that does not start, is
decided by a proven function of the core; on the emulated boards a new
system is tried, given up, tried again and settled on in one run. The
same scenarios produce the same trace on all three
architectures. Requirements, code, proofs and tests are tied together by
checks that fail when one changes without the others, and the checks are
themselves tested with planted faults.

What is proven and what is tested: the scheduling logic, the validator of
the configuration, the check of the kernel's state, the checksum,
SHA-256, the check of a signature and the decision which system starts
after an update are proven in Lean.
The step from the configuration to the registers of the protection unit
is model-checked and tested on the emulators, not proven; and no real
board has run DeRTOS yet (Phase 4).

## TL;DR

DeRTOS is a small real-time operating system for industrial sensors, written in Rust. The part that makes decisions is mathematically proven; the part that touches hardware is small and tested on three processor types. Today it boots, schedules tasks, isolates them from each other and lets them work together (messages, notifications, device interrupts, and a supervisor for faults), all in an emulator. It also decides how deep the machine may sleep while nothing runs, stops a task that runs for longer than its time budget, and does not start if a program has changed in flash or the system does not carry a valid signature (so far that of a public test key, and with nothing that protects the checking program itself); what the sleep saves is not measured yet, because there is no real board.

## ELI5

A sensor's little computer has several jobs to do, and something has to decide whose turn it is. DeRTOS is that referee. Most referees are trusted because people watched them for a long time and nothing went wrong. For this one we wrote the rules down as mathematics and had a computer check that the referee can never break them.

## How it is built

The kernel is split in two (see `docs/adr/0001-verified-core-thin-shell.md`):

- The **core** is the kernel as a pure state machine in safe Rust. It is
  translated to Lean 4 by Aeneas and proven correct.
- The **shell** is the small unsafe layer that executes the core's decisions
  on hardware. It is model-checked with Kani and tested.

DeRTOS is a static microkernel: tasks, priorities, memory regions and
communication paths are fixed at build time, and tasks are isolated from each
other by the memory protection unit.

Targets: Arm Cortex-M33 (lead), Arm Cortex-M4 and RISC-V RV32IMAC.

## Layout

| Path | Content |
|---|---|
| `crates/dertos-core` | Verified kernel core |
| `crates/dertos-kernel` | Shell, architecture-independent part: connects the core to a board |
| `crates/dertos-config` | Generator: turns the description of a system (`system.toml`) into the kernel's tables, and lists and signs its images, on the development machine |
| `crates/dertos-boot` | What a first stage checks before it starts a system: the signature of the list of its images, and every image |
| `crates/dertos-model` | Independent reference model of the core, and checks of the core against it |
| `crates/dertos-arch-cortex-m` | Shell for Cortex-M33 and Cortex-M4 |
| `crates/dertos-arch-riscv32` | Shell for RISC-V RV32 |
| `crates/dertos-user` | What a task starts through and calls the kernel with |
| `crates/dertos-semihosting` | Console and exit on an emulator, for tests |
| `boards/qemu` | Test scenarios on the three QEMU machines: the first stage, the kernel images, and in `tasks/` each task as a program of its own |
| `proofs/` | Lean 4 specifications and proofs |
| `xtask/` | Project automation: every check is a `cargo xtask` command |
| `ci/` | The container in which hosted CI runs the checks |
| `docs/assurance-case.md` | Why DeRTOS should be believed, and how far: each claim with its evidence and what is open |
| `docs/adr/` | Design decisions |
| `docs/requirements/` | Numbered requirements |
| `docs/safety/`, `docs/security/` | Safety manual (what a product must do itself), hazard analysis, threat model |
| `docs/verification/` | Verification plan, trusted base, proof audit, the compiler, tools and their qualification |
| `experiments/machine-code/` | Research for ADR 0031: machine code proven against a specification. Not part of the checks |

## Working with it

Install the tools listed in `docs/verification/tools.md`, then:

```sh
cargo xtask ci        # every check: format, lint, build, test, Miri, Kani, proofs, QEMU, traceability
cargo xtask deep      # seed faults and check that each is caught (slow)
cargo xtask inject    # change bits in running systems and report what becomes of them
cargo xtask           # list the individual checks and the boards
cargo xtask qemu mps2-an505   # run the scenarios on one board
cargo xtask extract   # regenerate the Lean code after changing dertos-core
cargo xtask key <file>   # make a private key that signs systems
```

## Licence

Licensed under either of Apache License, Version 2.0 (`LICENSE-APACHE`) or
MIT license (`LICENSE-MIT`) at your option.

Unless you explicitly state otherwise, any contribution intentionally
submitted for inclusion in DeRTOS by you, as defined in the Apache-2.0
license, shall be dual licensed as above, without any additional terms or
conditions.
