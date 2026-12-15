# Proof audit

Status: first audit, 2026-12-08, when the work that needs no board was
done. It is repeated before a release, and after the hardware phase.

## TL;DR

Lean checks that a proof proves its statement. Nothing checks that the statement says what the requirement says, so that was read: every proven requirement against its specification and its theorem statements, by two readers who had written none of them. Nothing was found that lets a proof cheat, and no theorem that is empty. Fourteen findings came of it. The most serious: what was proven of the update decision did not rule out settling on a new system without trying it. The code was right and the theorems said too little; they now state the decision case by case. Seven requirements said more or less than what is proven and were reworded, new or stronger theorems close seven gaps, and the build now refuses a specification that calls the code it specifies. What is still argued and not proven is listed at the end.

## ELI5

A proof is like a sum that a very strict teacher has marked right. But the teacher only checks the sum, not whether it was the sum we were asked to do. So two people who had not done the homework read every question next to every answer. Most fitted. A few answers were for a slightly easier question, and those we did again.

## What an audit can find

A proof assistant leaves five things to people.

1. Whether anything lets a proof skip its work.
2. Whether all of the code is translated and has a theorem.
3. Whether a specification stands on its own, or only repeats the code.
4. Whether what a theorem assumes can ever be true.
5. Whether a statement says what its requirement says.

A sixth is not about Lean: what the model checks leave out.

The first four were answered by programs, and what could be turned into a
check of every build was. The fifth and sixth were read.

## Who read

Two fresh instances of the AI assistant that wrote the proofs. Each was
given the requirement texts, the specifications and the theorem
statements, and was asked where they differ; neither was given the
author's view. One read the kernel, the scheduler, time, messages,
budgets and the configuration; the other read the checksum, SHA-256, the
signatures, the update decision and every Kani harness, and compared the
constants of the specifications with the standards. The author checked
each finding before acting on it.

This is a second reading by readers who did not write what they read. It
is not the independent review that an assessment asks for: the readers and
the author are the same kind of machine, and no person has yet read the
statements (safety plan, open items).

## What the programs found

| Question | Result | How it is kept true |
|---|---|---|
| Axioms | 2650 theorems, each resting on Lean's three axioms only | `Audit.lean`, in every build; tested with a planted gap and a planted axiom |
| Ways around a proof | None of `axiom`, `opaque`, `unsafe`, `partial`, `implemented_by`, `extern`, `native_decide`, `sorry` in `proofs/DeRTOS` | The audit above finds what any of them would do to a theorem |
| Translation | Each of the 112 functions of the core is in the generated file, none as a mere declaration | `extract-check` regenerates and compares; Charon refuses what it cannot translate |
| A theorem for each function | Every generated function is named in the statement of a theorem. Left out are only what Lean and Aeneas derive for a type, and constants | `trace`: every public function has a theorem named after it. Private ones are covered through the public ones that call them |
| Specifications on their own | 276 declarations, all of `Spec/` and every definition of `Proofs/` that a statement can use, take only types from the generated code | New: `Audit.lean` fails otherwise, tested with a planted specification that calls the scheduler |
| Assumptions that can be true | A valid configuration with two tasks, a shared memory and a channel, and a consistent state of it in which one task waits for the other | New: `Proofs/Witness.lean` |

## What the readers found

Each finding was checked against the files. "Proven" below means a
theorem that carries the requirement's tag.

| # | Requirement | Finding | What was done |
|---|---|---|---|
| 1 | REQ-UPD-004 | The seven proven properties of the update decision bounded the oldest version that may start only from below. A decision that settles at once on a system that is asked for, without a trial, met all seven; so did one that jumps past the system that was tried to a newer one. The code does neither; the model check and the tests said so, the theorems did not | The specification now says what the oldest version is once a trial is over, and names the decision in each of three cases: a system asked for, the settled system there, neither. Proven. Both wrong decisions are now excluded |
| 2 | REQ-UPD-003 | "The newer of the systems that may start is started, the first if both are of one version, and its version is the oldest from then on" had no theorem | Part of the third case above |
| 3 | REQ-UPD-003 | "One may start at the next start too" was proven for two places that are as they were. But the running system writes the other place | Proven anew: the place that a system was started from holds one that may start at the next start, so that start starts a system whatever the other place then holds |
| 4 | REQ-CFG-001 | "The validator accepts every configuration that meets these conditions" left out three that it also checks: what a fault means (REQ-CFG-009), budgets (REQ-CFG-012), and that no memory of the kernel is declared shared | Text corrected; the validator carries the tags of all it checks |
| 5 | REQ-KRN-003 | "Halts if the state is not one that an entry can have left" says more than is true. The check is four properties that every entry keeps. A state can have all four and still be one that no entry leaves, for example a sender that waits although its receiver waits for a message | Title and text say what is checked, and that not every impossible state is found |
| 6 | REQ-KRN-003 | "The codes differ in four bits" was a test, not a theorem | Proven: two codes are the same or differ in at least four bits |
| 7 | REQ-SLP-003 | "Nothing can make a task runnable again" is about every later entry. The theorem was about one entry. The shell stops the system on this | Proven: once no task is runnable, none waits for a time and none for an interrupt of its own, every later entry, whatever its event, leaves it so and selects no task |
| 8 | REQ-IPC-004, REQ-CFG-007 | "No tasks wait for each other in a circle" stood only in comments | Proven: in a consistent state of a valid configuration no task waits for itself, directly or through others |
| 9 | REQ-SUP-001, REQ-SUP-002, REQ-BUD-004, REQ-IPC-006, REQ-IPC-004, REQ-TIME-001 | Each was tagged only on a theorem that proves part of it; the theorem that proves the rest, mostly that of the whole entry, did not carry the tag. The trace report showed less evidence than there is | Tags added |
| 10 | REQ-IPC-002, REQ-NTF-001, REQ-KRN-002 | "Nothing is handed over" when a task faults is not so: its supervisor is notified. "An event of a task that is not runnable changes no task" forgot the charge of the task that ran | Texts corrected |
| 11 | REQ-IMG-001 | The Lean specification of the checksum is the code written again: the same mirrored polynomial, the same eight steps. Only the model check tied it to CRC-32C as it is usually written | Proven in Lean: the polynomial is 0x1EDC6F41 mirrored, and the specification gives the known check value for "123456789" |
| 12 | REQ-SHA-001, REQ-KRN-001 | `sha256::with` and `finish` are proven for a hash that the core has made, and `assumptions.md` said that no function has a precondition | Listed there, with why no other hash can occur; the base case carries the tag |
| 13 | REQ-CLK-001 | The model check of the SysTick count assumed a running counter. The clock also calls it for a stopped one | New harness: for any registers the count is computed without a fault, and is zero while stopped |
| 14 | REQ-IMG-001 | Found by the author while writing the compiler argument: the self-test compared every function of the compiled core with its model on the boards, except the checksum | The self-test compares it too |

Examined and found to say what the text says: the other requirements
with a proof (44 have one), the specifications of SHA-256 and LMS against
FIPS 180-4 and RFC 8554 (all 64 round constants and the initial hash
recomputed from the primes; the parameters, the four domain constants,
the checksum and both algorithms of RFC 8554 compared with its text),
and all Kani harnesses but the one of finding 13.

## What the model checks leave out

36 harnesses. None can pass for an empty reason: the assumptions that
there are can be met, no loop is cut short without the run failing, and
no comparison has the same code on both sides.

- **Bounds.** The comparisons of the core with the model are for tables
  of up to three tasks and two entries of every other table, and of the
  validator for two tasks, two regions and two channels. No requirement
  rests on such a harness alone: each also has a proof for tables of any
  size. The six requirements that are model-checked and not proven (the
  three memory protection units, no region writable and executable, the
  bits of the interrupt controllers, the timer) have harnesses over every
  input.
- **Budgets.** The harnesses for what an event does have no budgets,
  except the one for a restart. Only a restart reads a budget there.
- **One event.** The harness for what is decided checks the timer's
  event. That any other event is "apply, then decide" is proven.
- **The pure part only.** For REQ-CTX-002, REQ-IRQ-004, REQ-TIME-001 and
  REQ-BUD-003 the harness is about a value. That the shell then uses the
  value is tested.
- **RISC-V timer.** REQ-CLK-001 is model-checked for SysTick. The RISC-V
  timer takes the wake-up time as it is, in one write, and has no
  harness.
- **Before the compiler.** Kani, like the proofs, is about the program
  before machine code is made of it (`compiler.md`).

## What is still argued, not proven

A reader of the evidence should know these. None is new; the audit put
them in one place.

- **Statement and requirement.** That a statement says what its
  requirement says remains a reading. This audit is one.
- **Evidence is declared for a requirement, not for each of its
  sentences.** Several requirements have a proven sentence about the core
  and a tested one about the shell: "the system halts" (REQ-KRN-003), "at
  every entry the kernel checks" (REQ-CTX-002, REQ-IPC-004), "the kernel
  is entered by the timer" (REQ-SLP-002, REQ-BUD-002, REQ-BUD-003), "the
  system never sleeps past a deadline" (REQ-TIME-001). The trace report
  shows which theorem and which test.
- **From one entry to all time.** Most theorems are about one kernel
  entry or one start. That a property holds for ever also needs the shell
  to pass each entry what the entry before left, and the first stage each
  start what the start before kept (`assumptions.md`). Tested, and kept
  twice, not proven. Proven across entries: a consistent state stays one,
  and nothing runs again once nothing can.
- **A budget over a period.** No task gets more than its budget in a
  period: by the argument in ADR 0020, not one theorem.
- **From the configuration to the running table.** The validator is
  proven on the configuration. The kernel acts on its own table, which
  the shell fills from the configuration. So "no task can, by faulting,
  stop a more critical one" (REQ-CFG-009) is proven of the configuration
  and holds of the system by that copy. The theorems about waiting take
  the copy of the priorities as a hypothesis.
- **No task keeps waiting for a faulted task** (the title of
  REQ-IPC-003). Proven: a fault releases every task that waits for the
  task, and a message to a faulted task fails at once. That therefore no
  task ever waits for a faulted one follows by going through the entries
  from the start; it is not a theorem, and not among the four properties
  that the kernel checks at every entry.
- **Never more than one message at an entry** (REQ-IPC-001). True of the
  specification by its form: an entry has one effect. Not a theorem.
- **Signals, interrupts and sleep states are not part of a valid
  configuration.** The validator has nothing to check in them (ADR 0016,
  ADR 0017, ADR 0019); a wrong entry there is a wrong description, which
  a review finds.
- **The LMS specification is not evaluated in Lean.** SHA-256 and the
  checksum are, on one published example each. For LMS the tie to the RFC
  is the reading above, and the test case of the RFC that the compiled
  code passes; the theorem then carries it to the specification.
- **Registers of the hardware.** What the harnesses take a memory
  protection unit, an interrupt controller or a timer to do was compared
  with the manuals by the author and by a reader from memory, and with
  QEMU by the scenarios. A real board comes with the hardware phase.

## How to repeat it

- The programs: `cargo xtask lean` (the audit), `cargo xtask extract-check`,
  `cargo xtask trace`, `cargo xtask deep` (the planted faults).
- The reading: `cargo xtask trace` writes `target/trace-report.md`, which
  puts each requirement next to the statements of its theorems. Give it,
  `docs/requirements/kernel.toml` and `proofs/DeRTOS/Spec/` to a reader
  who wrote none of them, and ask where text and statement differ: a
  sentence without a theorem, a hypothesis that cannot hold, a conclusion
  that is trivially true, one step where the text says always, a
  specification that only repeats the code.
- After a change: `cargo xtask trace` fails when a requirement, a
  specification or a theorem statement has changed, until the change is
  read and accepted (`CLAUDE.md`, "Accepting is reviewing").
