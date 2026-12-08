# ADR 0010: Detecting faults of the hardware

Date: 2026-12-06. Status: accepted. The first mechanism, the check of the
kernel's state at every entry, is in place (REQ-KRN-003). Since then:
the second copy (ADR 0024), the check at an interval (ADR 0026) and the
injection of faults (ADR 0023). The watchdog and the diagnostics of
memory, clock and supply wait for a real board.

## TL;DR

DeRTOS cannot prevent a bit from flipping or a clock from stopping, but it detects such faults and brings the device to its safe state instead of continuing with a wrong result. The first detector is nearly free: the kernel checks at every entry that its state has the properties that the proofs say every entry leaves, so anything else can only be a hardware fault or an attack. Watchdog, memory, clock and supply diagnostics follow with the first real board.

## ELI5

Even a perfect driver cannot stop a tyre from bursting. What a good driver does is notice at once and pull over safely. DeRTOS does the same for the chip it runs on: it keeps looking for signs that the hardware has gone wrong, and stops safely when it sees one. One sign is easy to spot. We proved which situations the system can ever be in, so if it finds itself in any other, the hardware must have slipped.

## Context

The proofs and tests so far address systematic faults: mistakes in design
and code. Hardware adds random faults that no design removes: a bit flips
in memory, an oscillator stops, the supply dips, flash decays. For these, a
safety function must detect a sufficient share within a bounded time and
react (IEC 61508-2 clause 7.4, with the measures of its Annex A). Much of
that belongs in the kernel, because only the kernel sees every task and
every trap. The same mechanisms resist an attacker who disturbs the supply
or the clock on purpose.

## Decision

1. **Detect and react; never continue silently.** Every detected hardware
   fault ends either in the stop of the affected task with a report to the
   supervisor, or in the safe state of the device (`Board::halt`).
2. **The proven invariants are checked while running** (since Phase 2). At every
   kernel entry, before the core is asked to decide, the kernel checks that
   its state satisfies the invariant that the proofs establish for every
   reachable state. The proofs make this check free of false alarms: a
   violation cannot come from the software. The validator of the static
   configuration (ADR 0011) is the same kind of check
   for the tables that never change.
3. **Diagnostics in Phase 5**, each traced to a hazard in
   `docs/safety/hazard-analysis.md`: a windowed watchdog on an independent
   clock, fed only when every critical task has met its deadline; memory
   tests at start-up and in the background; a checksum of the image
   (built for the start-up in ADR 0022); a cross-check of two time
   sources; read-back of protection and
   configuration registers; a supply monitor.
4. **How often a diagnostic runs is configuration**, derived from how
   quickly the product must react, and checked by the validator. Tests
   cost energy; the interval is where a product trades one for the other.
   (As built, ADR 0026: one interval that the product declares, and no
   validator that compares it with a reaction time.)
5. **Diagnostics are tested by injecting faults**: bits flipped in the
   emulated memory and registers must be detected. This extends
   `cargo xtask deep`.

## Consequences

- Kernel state is stored so that it can be checked: any bit pattern must be
  safe to examine. A value that Rust could not represent is recognised as
  raw data before it is used as a task state.
- What the check of Phase 2 covers (REQ-KRN-003). The state of each task
  is kept as a code, a time and the number of a task; the codes, seven
  since ADR 0021, differ in four bits, so up to three changed bits in a
  code are always noticed, and a time or a task where the state has none
  is noticed too.
  The task that runs must be the one that the scheduler selects from the
  table, so any change to it is noticed, and so is a change of state that
  alters the choice. No task may sleep until a time before the last entry,
  and since Phase 3 every task that waits for another must have a channel
  to it (ADR 0015), and no task may wait for a message while a
  notification is kept for it (ADR 0016). The proofs show that every entry leaves such a state
  and that the check accepts exactly such states, so it raises no false
  alarm.
- What it does not cover: a wake-up time that changes to another time that
  is not in the past, a code that changes in four or more bits into
  another code without altering the scheduler's choice, a notification
  that appears or vanishes for a task that does not wait for a message,
  and the saved registers of a task. These need a second copy to compare
  with: they are kept twice since ADR 0024.
- The check is tested by changing the kernel's state in tests on the
  development machine, bit by bit. Changing the emulated memory of a
  running system is `cargo xtask inject` (ADR 0023).
- The check costs a few instructions on every kernel entry, on purpose.
- A single processor core cannot fully check itself. Faults inside the
  core are covered only in part, by the watchdog and by flow monitoring;
  high coverage needs redundant hardware, which is the product's choice.
- DeRTOS provides mechanisms and states what each detects. Coverage
  figures and failure rates depend on the chip and belong to the product's
  analysis.
- Faults of the sensor element and of peripherals are detected in driver
  tasks, by plausibility and redundancy. The kernel contributes deadline
  supervision, time stamps and the report to the supervisor.
