# ADR 0015: Messages are small, synchronous, and sent only to a more urgent task

Date: 2026-12-06. Status: accepted; the table of channels and its rule are built, the three system calls follow.

## TL;DR

A task asks another task for something by sending it a message and waiting for the answer. Who may send to whom is a third table of the static configuration. The proven validator accepts a channel only if the receiver is more urgent than the sender; from that alone it follows that tasks cannot wait for each other in a circle and that no task waits for a less critical one. A message is four words that travel in registers, which the kernel already keeps in its own memory, so the kernel never touches the memory of a task. Larger data goes through memory that two tasks share.

## ELI5

Jobs may pass each other notes. A list written before the game says who may pass a note to whom, and the rule for the list is simple: you may only ask someone who is more important to the clock than you are, and then you wait for the answer. Because everybody only ever waits for someone above, nobody can end up waiting for someone who is waiting for them. A note is small enough for the referee to carry in his pocket; he never has to open anybody's drawer.

## Context

Tasks are isolated (ADR 0013, ADR 0014) and so far cannot cooperate at
all. A microkernel lives on communication between tasks: a driver task
serves the tasks that use its device. Communication is also where
isolation is usually lost again: a kernel that copies between the
memories of two tasks must check addresses and lengths that a task
supplies, and tasks that wait for each other can stop each other.

ADR 0009 requires that a more critical task never waits for a less
critical one.

## Decision

1. **Send, receive, reply.** A client sends a message to a server and
   waits until the server has replied. A server receives the next message
   sent to it, learns from whom it came, and replies to that task. There
   is nothing else: no queue, no buffer in the kernel, no time-out.
2. **A third table: channels.** `channels: &[Channel]`, where a channel
   names the task that sends and the task that receives. A task without a
   channel to another cannot send to it. In `system.toml` a task lists the
   tasks it sends to: `sends = ["store"]`.
3. **The receiver is more urgent than the sender.** The validator accepts
   a channel only if both tasks exist and the receiver has a strictly more
   urgent priority (REQ-CFG-007). This one rule gives three properties:
   - *No circle of waiting tasks.* Whoever waits, waits for a more urgent
     task; "more urgent" has no circles.
   - *No task waits for a less critical one.* A more urgent task is at
     least as critical (REQ-CFG-003), so the dependency rule of ADR 0009
     needs no rule of its own. It is proven as `Valid.sends_upwards`.
   - *A server is never busy with something less urgent than its client.*
     While a client runs, every more urgent task is waiting, so a server
     that can take the message takes it at once.
4. **A message is four words, in registers.** The kernel keeps the
   registers of every task in its own memory (ADR 0012). It delivers a
   message by copying four words from the saved registers of one task to
   those of another. It never reads or writes the memory of a task, so
   there are no addresses or lengths to check and no unsafe code in the
   delivery.
5. **Larger data is shared, not copied.** Two tasks that exchange more
   than four words declare a shared region (ADR 0011), which the validator
   judges like every other, and pass each other where in it the data is.
6. **A waiting task is never lost.** If a server is stopped by a fault,
   every task that waits for it continues and is told that its message
   failed.

## Consequences

- A task cannot send to a less urgent task, in particular not a critical
  task to a less critical one. That direction uses notifications, which
  never make the sender wait (the next step of Phase 3).
- Two tasks of the same priority cannot send to each other. One of them
  is the server and gets the more urgent priority.
- A client is delayed by its server and by the server's other clients.
  That is the usual cost of a server; how long a server may take is a
  matter of time budgets (Phase 5).
- Four words are enough for a request and its answer in a sensor: a
  command and a value, a reading and its time. A product that needs more
  shares memory, and the kernel stays out of it.
- The kernel now validates three tables at boot (REQ-CFG-004).
