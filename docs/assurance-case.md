# Assurance case

Status: second version, 2026-12-15, after the hardware phase on one
board, the NUCLEO-U575ZI-Q (STM32U575, Cortex-M33). The first version,
of 2026-12-08, came before DeRTOS had run on a real board. This is an
argument with its evidence, not a certificate, and nobody independent has
reviewed it.

## TL;DR

The one page that says why DeRTOS should be believed, and how far. The claim at the top is split into eleven smaller claims. Each names its evidence as requirements and as commands that anyone can run, says what it rests on without proof, and says what is still open. The honest summary: the logic of the kernel is proven; that the proofs fit the requirements has been read twice; everything around the proven core is tested on three emulated processors and, for the Cortex-M33, on one real chip, where the mechanisms that need hardware (watchdog, second clock, supply monitor, checked RAM, write protection) are shown as well; only a few times are measured, and no current.

## ELI5

If you say "my bridge is safe", people ask "why?". You answer "because the steel is strong, the plan is right, and it was built to the plan", and for each of these they ask "how do you know?" until you can point at a test anybody can repeat. This is that list of answers for DeRTOS, with the places marked where the answer is still "we have not checked that yet".

## How to read it

- **Evidence** names requirements of `docs/requirements/kernel.toml`.
  `cargo xtask trace` writes `target/trace-report.md`, which shows for
  each requirement its code, theorem statements, model checks and tests,
  and fails if one has none of a kind it declares.
- **Check** is the command that passes. `cargo xtask ci` runs all of them
  but `deep` and `inject`.
- **Rests on** is what is believed without proof here.
- **Open** is what is missing. An open point is not covered by anything
  else on the page.

## The claim

> A system built on DeRTOS, by a product that keeps the conditions of the
> safety manual, runs its tasks as its description says, keeps them from
> disturbing each other, and on a fault of a task, of what the kernel
> keeps or of an image does what the description says: as far as that can
> be shown on three emulated processors and one real Cortex-M33.

It is not a claim of a safety integrity level, of a failure rate, or
about a product: the board code of a product does not exist.

## The claims under it

### C1. The core does what its specification says

| | |
|---|---|
| Argument | The core is 33 public functions of safe Rust without dependencies. Each is translated to Lean and proven against a specification, for every input, with no run-time error |
| Evidence | The 45 requirements with a proof, REQ-KRN-001 first; 2669 theorems, none resting on more than Lean's three axioms; no specification calls the code it specifies |
| Check | `cargo xtask lean`, `cargo xtask extract-check`, `cargo xtask core-surface` |
| Rests on | Lean's checker; the translation by Charon and Aeneas (`docs/verification/trusted-base.md`) |
| Open | Nothing known |

### C2. The specification says what the requirements say

| | |
|---|---|
| Argument | A proof is worth what its statement says. Statement, specification and requirement were read against each other by readers who wrote none of them; a later change to any of the three fails the build until it is read and accepted |
| Evidence | `docs/verification/proof-audit.md`: 14 findings, each fixed or listed. `docs/requirements/trace.lock` |
| Check | `cargo xtask trace` |
| Rests on | The reading. It was done by the AI assistant that wrote the proofs, in fresh instances |
| Open | No person and no independent party has read the statements. Evidence is declared for a requirement, not for each of its sentences. What is argued and not proven is listed in the audit |

### C3. The machine code does what the source does

| | |
|---|---|
| Argument | The compiler is not qualified. The compiled core is compared with a separately written model on each target, the settings are fixed, builds repeat, and the compiler's known faults were reviewed against what the code uses. The compiler's own tests and those of its `core` library are run, the second for the targets. Every kind of syntax in the shipped code has a test that runs on each target, or a reason for none |
| Evidence | REQ-PORT-001; 3 046 903 cases agree on each of three emulated processors, and on a real Cortex-M33 when run by hand (REQ-PORT-002, ADR 0032); `docs/verification/compiler.md` |
| Check | `cargo xtask qemu` (scenario `selftest`), `cargo xtask kani`, `cargo xtask test`, `cargo xtask reproducible`, `cargo xtask tools`, `cargo xtask hoisted`, `cargo xtask constructs` |
| Rests on | The cases that run. The model being wrong in the same way is unlikely, not excluded |
| Open | One known fault of the pinned compiler gives wrong code for the targets with other settings. A second, found by this project on 2026-12-09, gives wrong code for RISC-V with these settings, for multiplications of a form that no program of DeRTOS has; every build is searched for the form (`cargo xtask hoisted`, SM-R9), and its cause is not known. The core inside a kernel image is translated separately from the core inside `selftest`. A product that needs a qualified compiler has a step of its own (SM-R3). Planned: the project qualifies its tools itself, and for the core checks the machine code (ADR 0031) |

### C4. The shell carries out what the core decides

| | |
|---|---|
| Argument | The shell is small, makes no decision, and is the only unsafe code besides the board. It is tested: one expected output for every scenario on three processors of two architectures, the pure parts model-checked, and faults planted in it must make a scenario fail |
| Evidence | REQ-SHL-001, REQ-CTX-001, REQ-CTX-002, REQ-TSK-001, REQ-TSK-002, REQ-CLK-001, REQ-IRQ-004, REQ-MPU-001 to REQ-MPU-006, REQ-SET-001, REQ-SLP-004, REQ-BUD-005; the planted faults of `xtask/src/deep.rs` |
| Check | `cargo xtask qemu`, `cargo xtask kani`, `cargo xtask miri`, `cargo xtask stack`, `cargo xtask deep` |
| Rests on | QEMU as a model of three processors, their timers, interrupt controllers and protection units; the manuals |
| Open | Not proven. On the real board the interrupt of a timer wakes the task that waits for it, from sleep and from under a task that computes (scenario `timer`, ADR 0032); the emulated boards show an interrupt only while its task runs |

### C5. A description that is accepted keeps tasks apart

| | |
|---|---|
| Argument | The validator is part of the proven core. It accepts exactly the valid descriptions, and of a valid one it is proven that no task reaches another's or the kernel's memory unless both declare it, that no memory is writable and executable, that messages go to more urgent tasks only, and that no fault stops a more critical task. It runs at build time and again before the first task |
| Evidence | REQ-CFG-001 to REQ-CFG-014 |
| Check | `cargo xtask lean`, `cargo xtask test`, `cargo xtask qemu` |
| Rests on | The generator, which is tested, and the description of the machine (SM-B12) |
| Open | What the validator cannot know is in the safety manual (SM-D1 to SM-D14). Shared memory cannot be declared yet |

### C6. Tasks cannot disturb each other while they run

| | |
|---|---|
| Argument | Memory: the protection unit holds the regions of the task that runs and no others. Messages and notifications: only along what the description allows, and a task that tries otherwise is stopped. Time: the most urgent task runs, a task with a budget gets no more, and a wake-up is never late by the kernel's doing. Faults: a task that misbehaves is stopped, only that task, and runs again only if its supervisor restarts it |
| Evidence | REQ-MPU-005, REQ-SCHED-001, REQ-SCHED-002, REQ-TIME-001, REQ-TIME-002, REQ-SYS-001, REQ-IPC-001 to REQ-IPC-007, REQ-NTF-001 to REQ-NTF-004, REQ-IRQ-001 to REQ-IRQ-003, REQ-BUD-001 to REQ-BUD-004, REQ-FLT-001 to REQ-FLT-003, REQ-SUP-001 to REQ-SUP-003, REQ-KRN-002, REQ-KEY-001; scenarios `isolation`, `ipc`, `notify`, `irq`, `budget`, `timeout`, `faults`, `supervisor`, `keys` (a device's key read by one task only). Tasks have no unsafe code |
| Check | `cargo xtask lean`, `cargo xtask qemu`, `cargo xtask tasks` |
| Rests on | C1 to C4. That a property of one kernel entry holds for ever needs the shell to pass each entry what the entry before left (`docs/verification/assumptions.md`) |
| Open | No more than a budget in a period is argued, not one theorem (ADR 0020). Whether the budgets of a system fit its deadlines is nobody's calculation (SM-D2). A task without a budget that hangs is found only by another task or a watchdog |

### C7. A change in what the kernel keeps or in an image is noticed

| | |
|---|---|
| Argument | Every value that the kernel keeps between two entries is kept twice and compared when it is read; the state is checked for four proven properties at every entry; every image has a checksum that is checked before any task runs and again at a declared interval. A difference stops the system |
| Evidence | REQ-KRN-003, REQ-KRN-004, REQ-IMG-001 to REQ-IMG-004, REQ-CHK-001, REQ-CHK-002; bits changed in running systems: none in the kernel's memory went unnoticed and changed what the system did (ADR 0024, ADR 0026). On the device REQ-RAM-001: one wrong bit planted in RAM is corrected, two halt the system (ADR 0045) |
| Check | `cargo xtask inject`, `cargo xtask qemu` (scenarios `image`, `check`), `cargo xtask deep`; on the device `cargo xtask board corrected`, by hand |
| Rests on | A board that keeps its own values the same way (SM-B10) and whose `halt` reaches the safe state (SM-B3) |
| Open | Small samples of single bits, changed while the processor waits. Not found: the same change in both copies, the kernel's stack, the memory of tasks. A watchdog on the device that a task feeds, tested there (ADR 0034); which the chip can start at reset (ADR 0041); a task there can compare the watchdog's clock with the kernel's (ADR 0039); a task there is told when the supply falls (ADR 0042); the registers of the protection unit are read back at every entry (ADR 0043), and on Cortex-M the settings that never change (ADR 0044); all memory of a system there is in RAM that the chip checks, if an option bit says so (ADR 0045), and elsewhere there is no memory test (SM-P4): HAZ-12 to HAZ-15 are open in part |

### C8. Only a released system starts, and an update does no harm

| | |
|---|---|
| Argument | A first stage starts a system only if the list of its images carries a valid signature and every image is the one listed. Hash and signature check are proven to be SHA-256 and LMS as their standards state them. Which of two systems starts is a proven decision: none older than allowed, a new one on trial first, and while one may start one starts |
| Evidence | REQ-SHA-001, REQ-LMS-001, REQ-BOOT-001 to REQ-BOOT-008, REQ-UPD-001 to REQ-UPD-004; scenario `update` and the tampered runs `forged`, `relisted`, `misplaced`; bits changed in images, list and signature: all refused (ADR 0029) |
| Check | `cargo xtask lean`, `cargo xtask qemu`, `cargo xtask inject`, `cargo xtask deep` |
| Rests on | The strength of SHA-256 and LMS; a key that is kept as SM-R5 says; the conditions on the first stage and its words (SM-B16, SM-B17) |
| Open | The chip can protect the first stage against writing, which the product sets and code with the kernel's rights can take back (ADR 0040, SM-B16); nothing checks the first stage, and nothing protects the words it keeps (a log of records with a checksum, each written twice, ADR 0037); no protocol receives a whole system (SM-P7); a device's key is kept from every task but one (ADR 0047), not from the first stage, the kernel or a debug probe (SM-P7, SM-P8). THR-06 and THR-07 are partly open |

### C9. The processor sleeps as deep as allowed and wakes in time

| | |
|---|---|
| Argument | When no task runs, the core names the deepest sleep state that every waiting task and device tolerates and from which the processor is awake before the next deadline, and sets the timer early by the time that waking takes. Proven |
| Evidence | REQ-SLP-001 to REQ-SLP-005, REQ-TIME-001 |
| Check | `cargo xtask lean`, `cargo xtask qemu` (scenario `sleep`), `cargo xtask board` (by hand: the device goes into Stop 2 exactly in the scenarios that print a sleep at depth 2; with the probe connected its clocks stay on, so the run `alone` shows without it that the chip really stops and wakes in time, ADR 0036) |
| Rests on | A table of sleep states that is true of the machine (SM-B8) |
| Open | Nothing is measured: no current, no wake-up time. The emulated boards have two made-up states; the device declares their waking times, which it beats. The run without a probe has the board's sleep and the kernel's clock, not the kernel |

### C10. The hazards and threats are known, and each is answered or listed as open

| | |
|---|---|
| Argument | The hazard analysis and the threat model list what can go wrong, with the mechanism and the requirements for each, and say what is not covered. Every requirement is named in one of them, and they change with the code |
| Evidence | `docs/safety/hazard-analysis.md` (27 hazards), `docs/security/threat-model.md` (16 threats) |
| Check | `cargo xtask trace` fails for a requirement that neither names |
| Rests on | The lists being complete. They were made by the developer and the assistant |
| Open | No review from outside. No analysis of a product: the hazards of a real sensor are its maker's. No mapping to the clauses of IEC 61508 and IEC 62443 (needs the texts) |

### C11. The evidence is what it claims to be, and stays so

| | |
|---|---|
| Argument | A check that cannot fail shows nothing. So faults are planted and must be caught: in proofs, in specifications, in the shell, in the checks of injected faults. And every link from requirement to code, proof and test fails on a one-sided change; tools are pinned; documents are checked for their summaries |
| Evidence | The planted faults of `xtask/src/deep.rs`, each with the failure it must cause; `docs/verification/verification-plan.md` |
| Check | `cargo xtask deep`, `cargo xtask seeds`, `cargo xtask trace`, `cargo xtask tools`, `cargo xtask documents`, `cargo xtask coverage` |
| Rests on | The planted faults being the kind that matter |
| Open | `deep` and `inject` are not part of `ci`. Hosted CI runs them on every change again since 2026-12-15 (it was off from 2026-12-08, and before that had last run them to the end on commit `4ec56ea`); they also run on the development machine before a change of the core, the shell or the checks is pushed (verification plan) |

## What the case rests on, in one place

1. The conditions of use in `docs/safety/safety-manual.md`. Without them
   no claim above holds.
2. The trusted base in `docs/verification/trusted-base.md` and the
   assumptions in `docs/verification/assumptions.md`.
3. The emulator, and one chip. Every test of the shell, of the first
   stage and of whole systems ran in QEMU; for the Cortex-M33 the
   scenarios also ran on an STM32U575, by hand.

## What is open, in one place

In the order in which it weakens the claim:

1. **One real chip, by hand.** 23 scenarios run on an STM32U575 (ADR
   0032, REQ-PORT-002), eight of them on its devices alone: the watchdog
   (twice), the second clock, the sensor, a timer, the supply monitor, Modbus RTU
   and the reference application (REQ-APP-001). The Cortex-M4 and RISC-V
   ports have no real board. Only a few times are measured, no current;
   the supply was not lowered, only its interrupt raised; the board code
   of a product does not exist.
2. **The mechanisms that need hardware**: protection of what the first
   stage keeps, and a source of random numbers on the device. The
   watchdog, the second clock, the supply monitor, the protection of the
   first stage and RAM that the chip checks are there on one chip, and a
   product has to use them.
3. **No independent review**, of the requirements, of the statements, or
   of this case (safety plan, open items).
4. **The compiler** is trusted on tests (C3). ADR 0031 is the plan to change that.
5. **The shell is tested, not proven** (C4).
6. **What a system needs beyond a kernel**: receiving an update over a
   protocol, shared memory in a description, a method to get the check
   interval and the budgets from a reaction time.
7. **No clause-by-clause comparison with the standards.**
