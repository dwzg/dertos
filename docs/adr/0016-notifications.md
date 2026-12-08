# ADR 0016: A notification is a bit that a task sets for another without waiting

Date: 2026-12-06. Status: accepted and built.

## TL;DR

A task tells another task that something has happened by setting one of 32 bits for it, and carries on at once: it never waits. Who may set which bits for whom is a fourth table of the static configuration, and it may point in any direction, because nobody waits. The receiver gets its notifications through the same call with which it waits for a message: before any message, all at once, and at once if it is already waiting. A task that notifies as the table does not let it is stopped. The kernel keeps one word per task and checks at every entry that no task waits while a notification is kept for it, which is proven to hold.

## ELI5

Besides passing notes, jobs can ring each other's bells. Each job has a row of little bells, and a list written before the game says who may ring which. Ringing takes no time and you do not wait for anyone to listen. When a job next looks up, it sees which of its bells have rung; if it was already listening, it hears them at once. A bell that rings twice before anyone looks has still only rung.

## Context

A message (ADR 0015) makes its sender wait, and may therefore go only to a
more urgent task. Three things cannot be said that way:

- A more urgent task tells a less urgent one that there is work for it: a
  driver tells the task that evaluates its readings, a critical task tells
  the task that reports.
- An interrupt tells its driver task that the device wants attention. The
  kernel cannot wait for a task.
- A task is told that a time has come, or that another task has faulted
  (the supervisor of this phase).

All three say only *that* something has happened, to a task that will look
when it can.

## Decision

1. **A notification is one of 32 bits of a task.** Setting it never
   waits. Setting a bit that is already set changes nothing: notifications
   are not counted and not queued, so the kernel keeps one word per task,
   whatever tasks do.
2. **A fourth table: signals.** `signals: &[Signal]`, where a signal names
   the task that notifies, the task that is notified, and the bits that
   the one may set for the other. In `system.toml`:
   `notifies = [{ task = "store", bits = 0b11 }]`. One signal must include
   every bit of a call; the generator refuses a task that names the same
   task twice, so there is at most one to look at.
3. **In any direction.** There is no rule about urgency or criticality:
   the rule of ADR 0015 exists because a sender waits, and here nobody
   does. The validator has nothing to check in this table. A signal that
   names a task that does not exist allows nothing, because the core looks
   for the task before it looks for a signal.
4. **One place to wait.** A task receives notifications through the call
   with which it asks for a message. The call returns either a message or
   notifications. Notifications come first, all that are kept at once, and
   are then no longer kept (REQ-NTF-002).
5. **A notification wakes only a task that waits for a message.** That
   task gets it at once and runs when its priority says so (REQ-NTF-001).
   A task that sleeps until a time, or waits for a server, is left alone
   and finds the notification when it next asks for a message: a call
   that waits for one thing returns for that thing only.
6. **A notification that the table does not allow is a fault of the
   caller**, as with a message without a channel: a bit outside the
   signal, no bit at all, or a task without a signal to that task
   (REQ-NTF-001).
7. **A notification for a stopped task is dropped.** The task that set it
   is not told; it does not wait for anything it could be told.
8. **The core decides, the shell carries.** The core's decision now names
   what is handed to a task: nothing, a message from one task to another,
   or notifications to a task. The shell keeps the word of each task in
   kernel memory and leaves handed-over notifications in the registers
   that it keeps (ADR 0012): the bits in the first word of the message,
   and one where a message would leave zero (REQ-NTF-004). Still no
   memory of a task is read or written.
9. **No task waits while a notification is kept for it.** This is part of
   the state that the kernel checks at every entry (ADR 0010), and the
   core is proven to keep it (REQ-NTF-003). It is what "not lost" means
   here: the only way to keep a notification from a task is for the task
   not to ask.

## Consequences

- A task that receives must deal with both answers of the call. The task
  library returns them as two cases of one type, so the compiler asks for
  both.
- The receiver learns that a bit was set, not how often and not by whom.
  A system that needs to know who gives each sender bits of its own; the
  table then guarantees it. A system that needs counts or data uses a
  message, or shared memory with a notification to say that it changed.
- A less urgent task that is allowed to notify a more urgent one can make
  it run. It can do so only while it runs itself, so a task between the
  two in urgency can be delayed by the time that one notification takes
  to handle, and a task more urgent than both not at all. Whether a signal upwards is wanted is a question for the review of the
  configuration; time budgets (ADR 0020) bound the effect.
- The kept notifications are kernel state that a hardware fault can
  change without the check noticing, unless the task waits for a message:
  a notification can appear or vanish. A task must tolerate a notification
  without cause. (Since ADR 0024 the notifications are kept twice, and a
  changed bit halts the system: HAZ-08.)
- The kernel has five system calls, and four tables of which the validator
  judges three.
- Interrupts are notifications that the kernel sets for the task that
  the interrupt belongs to (ADR 0017); timers can follow the same way if
  a task ever needs to wait for a message and a time at once. (It does,
  and ADR 0021 gives the wait a time limit instead.)
