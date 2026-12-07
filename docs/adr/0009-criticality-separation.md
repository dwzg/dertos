# ADR 0009: Separating tasks of different criticality

Date: 2026-12-06. Status: accepted. The rules about memory, urgency,
dependencies and faults are in the validator (ADR 0011, ADR 0015,
ADR 0018). Time budgets exist since ADR 0020; the rule about urgency
makes no exception for them yet.

## TL;DR

Every task declares how critical it is. A proven validator then rejects, at build time and again at boot, any configuration in which a less critical task could disturb a more critical one through memory, processor time, a dependency or a fault. The kernel treats all tasks alike at run time, so the separation costs nothing there.

## ELI5

In a sensor, the part that keeps a machine from hurting someone matters more than the part that shows a nice status page. Each job gets a label that says how much it matters. Before the device is even built, a checker goes through the plan and refuses it if a less important job could get in the way of a more important one.

## Context

A sensor does things of different importance on one processor: the
measurement and the safe state on one side; communication stacks,
diagnostics and updates on the other. If nothing separates them, all of it
has to be developed to the highest integrity level, including a network
stack that nobody wants to certify. Standards allow software of different
integrity levels on one computer if non-interference is shown, in space and
in time (IEC 61508-3 Annex F).

"Safe" here is not Rust's `unsafe`. Whether a task is written in safe Rust
is the task's business; the separation must hold even if a less critical
task is wrong or hostile.

## Decision

1. **A task declares its criticality** in the static configuration: an
   ordered level, where a higher level is more critical. What the levels
   mean (for example a SIL) is the product's decision.
2. **The validator enforces non-interference**, as rules over the
   configuration. For any two tasks where one is less critical than the
   other:
   - *Memory.* The less critical task has no write access to any memory
     the more critical one can use. Sharing in the other direction is
     read-only for the less critical side.
   - *Time.* The less critical task does not have a more urgent priority,
     unless it has a time budget that the kernel enforces (budgets exist
     since ADR 0020; the exception is not built, so there is none).
   - *Dependencies.* The more critical task never waits for the less
     critical one: it does not call it and does not block on it.
   - *Faults.* The fault of the less critical task never stops or restarts
     the more critical one. Only the fault of a task that no other is more
     critical than may stop the system, and a supervisor is at least as
     critical as each task that it supervises.
3. **The validator is part of the core**: proven in Lean, run at build
   time, and run again at boot before the first task starts.
4. **No run-time mechanism.** The kernel does not know about criticality.
   Isolation by memory protection, priorities and the fault policy are the
   mechanisms; criticality is a property of the configuration.

## Consequences

- A product can develop its less critical tasks to a lower standard, or
  take them from elsewhere, and argue that they cannot affect the safety
  function. The argument is the validator's proof (`Valid.isolation`,
  `Valid.write_xor_execute`, `Valid.stack_private`) plus the enforcement
  by memory protection (ADR 0013).
- Some configurations that would work are rejected, for example a
  high-priority low-criticality driver without a budget. That is intended:
  the rules are simple enough to prove and to review.
- The rules also serve security: a compromised communication task is a less
  critical task that turned hostile (see `docs/security/threat-model.md`).
- The memory and time rules are REQ-CFG-001 to REQ-CFG-003, proven with
  the configuration format of ADR 0011. The dependency rule follows from
  REQ-CFG-003 and REQ-CFG-007: a task waits only for a more urgent task,
  which is at least as critical (`Valid.sends_upwards`, ADR 0015). The
  fault rule is REQ-CFG-009, proven with the fault policy of ADR 0018.
