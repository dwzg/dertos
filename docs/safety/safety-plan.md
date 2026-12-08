# Safety plan

Status: outline, grows with each phase. No certificate is claimed (ADR 0005).

## TL;DR

DeRTOS's safety job is to run a sensor's tasks correctly, on time and without them disturbing each other, and to reach a safe state when it cannot. Every hazard gets requirements, every requirement gets evidence, and `cargo xtask ci` shows that all of it is there.

## ELI5

First we list what could go wrong. For each item we write a rule that prevents it, and for each rule we keep proof that it is followed. A machine checks that nothing on the list is missing its proof.

## Scope

DeRTOS is a software element intended for use in industrial sensors with
safety functions. Its safety role is to run the tasks of such a sensor
correctly, on time and without interference between them, and to bring the
device to a declared safe state when it cannot.

The safety function itself (what is measured, what the safe state is) belongs
to the product built on DeRTOS. DeRTOS provides the mechanisms and the
evidence that they work.

## Approach

| Concern | Measure |
|---|---|
| Systematic faults in kernel logic | Formal proof of the core against its specification (ADR 0002) |
| Systematic faults in hardware-facing code | Minimal shell, model checking, tests on three architectures |
| Faults in one task spreading to others | Memory isolation, static configuration, and a declared meaning of each task's fault: stop, safe state, or a supervisor task that may restart it (ADR 0003, ADR 0018) |
| Resource exhaustion | No dynamic allocation; all resources fixed and checked at build time |
| Timing faults | Fixed-priority scheduling, proven wake-up behaviour, per-task time budgets (ADR 0020), later a watchdog |
| Random hardware faults | Detected and reacted to, since they cannot be prevented (ADR 0010): kernel state checked against its proven invariant at every kernel entry (REQ-KRN-003) and kept twice (REQ-KRN-004); watchdog, memory, clock and supply diagnostics with the first real board |
| Faults introduced by tools | Pinned tool versions, checked against what is installed; trusted base documented and kept small; compiled core compared with a reference model on every target (ADR 0008, `docs/verification/compiler.md`) |
| Parts of different criticality on one processor | Declared criticality per task; non-interference rules checked by a proven validator and enforced by memory protection (ADR 0009, ADR 0011, ADR 0013) |
| Evidence going stale | Every link between requirements, code, proofs and tests is a check that fails on a one-sided change (verification plan) |

## Lifecycle

1. A hazard is recorded in `hazard-analysis.md`.
2. Requirements that mitigate it are added to `docs/requirements/`.
3. The requirement is implemented and traced to proof, model check or test.
4. `cargo xtask ci` shows all evidence is present and passing.

A phase is complete only when every requirement it introduced has its
evidence.

## Open items

- Clause-level mapping to IEC 61508-3 once the text is available.
- Qualification of the tools by the project itself, the compiler first
  (ADR 0031): the tools are classified and the gaps named
  (`docs/verification/tool-qualification.md`); the validation of the
  compiler and the check of the image are not begun.
- Roles and independence of review: today there is one developer and one AI
  assistant; an assessment would need an independent reviewer. The proof
  audit (`docs/verification/proof-audit.md`) is a second reading by
  instances of the assistant that did not write what they read, and no
  more than that.
