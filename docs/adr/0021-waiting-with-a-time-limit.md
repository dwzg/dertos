# ADR 0021: A task can wait for a message until a time

Date: 2026-12-07. Status: accepted and built, on the emulated machines only.

## TL;DR

A task that waits for a message can give a time limit: the kernel makes it runnable again at that time if nothing has come. Until then it is in every respect a task that waits for a message. The limit is part of the task's state, so the timer, the sleep decision and the check of the kernel's state serve it with the code and the proofs that were there for sleeping tasks. A task whose wait has ended finds its registers unchanged, and that is how it knows. With this a task can serve messages and keep a deadline, and a task can notice that another has fallen silent.

## ELI5

Until now a player could either wait for the ball or wait for the clock, not both. Now a player can say: "I wait for the ball, but only until the whistle." If the ball comes, the player has it. If the whistle comes first, the player's hands are empty, and the player knows that nobody passed.

## Context

A task waited either for a time ("sleep until") or for a message or a
notification, without an end (ADR 0015, ADR 0016). Two things could not be
written as one task:

- A task that serves messages and has a deadline of its own, such as a
  driver that answers its clients and must poll its device every so often.
  It needed a second task for the time (ADR 0019).
- A task that expects a sign of life from another and must notice when
  none comes. A task that has faulted is reported to its supervisor
  (ADR 0018), and one that runs for too long is stopped by its budget
  (ADR 0020); one that simply stays silent was noticed by nobody
  (HAZ-03, HAZ-18).

ADR 0016 left open how to close this: a timer that sets a notification,
or a time limit on the wait.

## Decision

1. **The time limit is part of the state.** The state "waits for a
   message" carries an optional time. An eighth system call, "receive
   until", asks for a message with such a time; "receive" asks without.
2. **Until its time such a task waits for a message, with no
   difference.** A notification that is kept for it and a message that
   waits for it are handed over at once, whatever the limit, even one that
   has passed. A message or a notification that comes later makes it
   runnable and is handed to it. It limits how deep the machine sleeps as
   its entry says (ADR 0019), and the kernel checks at every entry that no
   notification is kept for it (ADR 0016).
3. **At its time it is woken like a sleeping task.** "The time that a task
   waits for" is one function of the core, for both states. The earliest
   wake-up time, the waking of due tasks and the check that no task waits
   for a time before the last entry are written and proven in terms of it,
   so the timer is set for a limit as for the end of a sleep, early by the
   time that waking the processor takes.
4. **A wait that ends at its time hands nothing over.** The shell changes
   no register of the task. The first word still holds the number of the
   call, which is neither what a message leaves there nor what
   notifications leave, and the library for tasks returns "nothing" for
   it. The same convention already tells a sender that its message failed
   (ADR 0015).
5. **The state is kept under a code of its own**, with the time where a
   sleeping task has its wake-up time. The seven codes still differ from
   each other in four bits (ADR 0010).

## Why a time limit, and not a timer that notifies

A timer that sets a notification needs a timer per task, or a table of
them, with states of its own: armed, expired, cancelled. A task that got
its message in time would have to cancel the timer, or find a stale
notification later and tell it from a fresh one. A limit on the wait has
none of this: when the wait ends, by a message or by the time, the limit
is gone with the state that held it. The core grew by one function and one
field, and no table.

## Why sending has no time limit

A task that sends waits for a more urgent task (ADR 0015), and that task's
fault releases it. What is left is a server that neither answers nor
faults: its budget ends that (ADR 0020), or its supervisor, which can now
wait for a sign of life until a time. A limit on sending would also have
to take a message back that the receiver may be about to read, and that is
a second mechanism for a case that the existing ones already cover.

## Consequences

- A task can serve messages and keep a deadline: it waits until its next
  deadline. A driver keeps its device working while it does so, because it
  waits for a message and not for a time alone (ADR 0019).
- A task can watch another: it waits for the other's notification until
  the time by which it must have come. The scenario `timeout` does this on
  three boards, and also serves a message with a wait that has a limit.
- Proven: after every kernel entry, a task that waits for a message with a
  time limit waits until a time after that entry (REQ-IPC-006); and what
  was proven of the timer and of the kernel's state now includes such
  tasks, because the specifications speak of the time that a task waits
  for. Model-checked and enumerated against the reference model as
  before; the enumeration has two more states and two more events and
  visits three million cases instead of 1.9 million.
- A task that waits until a time which has passed does not wait: it gets
  what is there, or nothing. That is a way to ask without waiting.
- There is no "now" for a task to read. A task with a period computes its
  deadlines from the start, as with "sleep until".
- When this was decided the time of a wait was not kept twice. Since
  ADR 0024 it is, as the rest of what the kernel keeps of a task, and a
  changed bit halts the system (HAZ-08).
- The kernel has eight system calls. The self-test image is larger than 23
  KiB on RISC-V; its limit is now 24 KiB.
