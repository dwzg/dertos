# DeRTOS

DeRTOS (Dennis' RTOS) is a real-time operating system for industrial sensors,
written in Rust and formally verified from the first line of kernel code. It
is built for low energy consumption, functional safety and cyber security,
using only open-source tools.

It runs on three emulated boards: Arm Cortex-M33, Arm Cortex-M4 and RISC-V
RV32IMAC. Since December 2026 it also runs on a real one, an STM32U575
(Cortex-M33): every scenario prints there what it prints in the emulators.

## What it does

- **Schedules** unprivileged tasks by priority and time, without a periodic
  tick.
- **Keeps tasks apart.** A system is generated from a description of its
  tasks (`system.toml`). Each task is a program of its own, with its own
  flash and memory, written without unsafe code. Memory protection stops a
  task that reaches outside its own.
- **Lets tasks work together.** Small messages with an answer,
  notifications, a device and its interrupt given to one task. Who may talk
  to whom is part of the description.
- **Contains faults.** What a fault of a task means is declared: the task
  stops, a supervisor is told and may restart it, or the system goes to its
  safe state. A task that runs past its time budget is stopped the same
  way. No fault and no restart reaches a more critical task.
- **Notices hardware faults.** At every entry the kernel checks that its
  state is one the proofs say is possible, and it keeps what it stores
  twice. It checks a checksum of every image before the first task runs and
  again at an interval, and halts if something has changed.
- **Starts only what was released.** A first stage starts a system only if
  it is signed (LMS, RFC 8554) and every image is the one listed. After an
  update an older system never starts again, and a loss of power never
  leaves a device that does not start.
- **Sleeps as deep as allowed** while no task runs: the deepest state from
  which the processor is awake in time for the next task.

The same scenarios give the same trace on all three architectures.

## What is proven, and what is not

- **Proven in Lean**, from the Rust source of the core: what the kernel
  decides at every entry (which task runs, what a message, a fault or a
  used-up budget leads to, how deep to sleep), the validator of a system's
  description, the check of the kernel's state, the checksum, SHA-256, HMAC, the
  check of a signature, and which system starts after an update.
- **Model-checked and tested, not proven**: the shell, and with it the step
  from the configuration to the registers of the protection unit.
- **Not there yet**: measured currents, a way to receive a whole system.
  The keys on the boards are public test keys.

Requirements, code, proofs and tests are tied together by checks that fail
when one changes without the others, and the checks are themselves tested
with planted faults. `docs/assurance-case.md` gives every claim with its
evidence and with what is open.

The paper about DeRTOS, how it was built and what it shows is
`publication/dertos.pdf`.

## Roadmap

| Phase | Content | State |
|---|---|---|
| 0, 1 | Tools and proofs end to end; boot and scheduling on three emulated boards | done |
| 2 | Isolation: generated configuration, memory protection | done |
| 3 | Communication: messages, notifications, interrupts, supervision | done |
| 4 | Energy | the sleep decision is done; on the board the chip sleeps in Stop with its clock on the crystal (ADR 0036); no current measured |
| 5 | Safety mechanisms | done as far as an emulator allows |
| 6 | Security: signed start, updates | done as far as an emulator allows |
| 7 | Sensor stack: drivers, one industrial protocol, keys for one task | begun: a temperature and humidity sensor on the board (ADR 0035), HMAC proven, a key that one task keeps (ADR 0046, 0047), a slave of Modbus RTU whose answers carry a tag (ADR 0048), a reference application (ADR 0049) |
| 8 | Assurance: proof audit, safety manual, assurance case | second versions of the safety manual, the assurance case and the proof audit, after the hardware phase |
| 9 | Tool qualification (ADR 0031) | the plan is written; the compiler is validated where we use it; research on proving the machine code itself is paused |
| | Real hardware: a board, measurements, watchdog | begun: twenty-three scenarios run on an STM32U575 (ADR 0032), with a watchdog that a task feeds (ADR 0034) and whose clock it compares with the kernel's (ADR 0039), a sensor on its I2C bus (ADR 0035), sleep in Stop (ADR 0036), words kept in flash (ADR 0037) and RAM that the chip checks (ADR 0045) |

The work is paused until the material that the open items wait for is here (`docs/progress.md`, "Paused"). What each phase built and what it left open is in `docs/progress.md`.

## How it is built

The kernel is split in two (see `docs/adr/0001-verified-core-thin-shell.md`):

- The **core** is the kernel as a pure state machine in safe Rust. It is
  translated to Lean 4 by Aeneas and proven correct.
- The **shell** is the small unsafe layer that executes the core's decisions
  on hardware. It is model-checked with Kani and tested.

DeRTOS is a static microkernel: tasks, priorities, memory regions and
communication paths are fixed at build time, and tasks are isolated from each
other by the memory protection unit.

## Layout

| Path | Content |
|---|---|
| `crates/dertos-core` | Verified kernel core |
| `crates/dertos-kernel` | Shell, architecture-independent part: connects the core to a board |
| `crates/dertos-config` | Generator: turns the description of a system (`system.toml`) into the kernel's tables, and lists and signs its images, on the development machine |
| `crates/dertos-boot` | What a first stage checks before it starts a system: the signature of the list of its images, and every image |
| `crates/dertos-constructs` | A test for every construct of the language that the shipped code uses, run on every board |
| `crates/dertos-model` | Independent reference model of the core, and checks of the core against it |
| `crates/dertos-arch-cortex-m` | Shell for Cortex-M33 and Cortex-M4 |
| `crates/dertos-arch-riscv32` | Shell for RISC-V RV32 |
| `crates/dertos-user` | What a task starts through and calls the kernel with |
| `crates/dertos-semihosting` | Console and exit on an emulator, for tests |
| `boards/qemu` | Test scenarios on the three QEMU machines: the first stage, the kernel images, and in `tasks/` each task as a program of its own |
| `proofs/` | Lean 4 specifications and proofs |
| `xtask/` | Project automation: every check is a `cargo xtask` command |
| `ci/` | The container in which hosted CI runs the checks |
| `docs/progress.md` | What each phase built and what it left open |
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
