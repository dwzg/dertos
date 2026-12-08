# ADR 0015: Messages are small, synchronous, and sent only to a more urgent task

Date: 2026-12-06. Status: accepted and built.

## TL;DR

A task asks another task for something by sending it a message and waiting for the answer. Who may send to whom is a third table of the static configuration. The proven validator accepts a channel only if the receiver is more urgent than the sender; from that alone it follows that tasks cannot wait for each other in a circle and that no task waits for a less critical one. A message is four words that travel in registers, which the kernel already keeps in its own memory, so the kernel never touches the memory of a task. Larger data goes through memory that two tasks share. A task that sends where it has no channel is stopped, and a task whose server is stopped continues with an error instead of waiting for ever.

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
   is nothing else: no queue, no buffer in the kernel, no time-out. (A
   wait for a message can have a time limit since ADR 0021; sending has
   none.)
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
   failed (REQ-IPC-003). A message to a server that has already been
   stopped fails at once.
7. **A call that the configuration does not allow is a fault of the
   caller.** A task that sends to a task to which it has no channel, or
   answers a task that does not wait for its answer, is stopped like a
   task that reaches outside its memory (REQ-IPC-001, REQ-IPC-002). Both
   are errors of the program, not conditions to handle, and a task that
   probes for channels gets no second try.
8. **The most urgent sender is served first.** A server that asks for a
   message gets the one of the most urgent task that waits to send to it,
   the first in the table among equals: the rule of the scheduler, and in
   the core the same proven loop.
9. **The core decides, the shell carries.** The core keeps three more
   states (waits for a message, waits to send to a task, waits for the
   answer of a task) and returns, with the task to run and the time to
   wake, at most one message to hand over: from which task to which. The
   shell copies the four words between the registers it keeps
   (REQ-IPC-005), in safe code. The receiver finds zero in the register
   that held the number of its call, and the number of the sender in the
   next: a server learns from the kernel who asks, and a task cannot
   pretend to be another. Whoever is handed nothing finds its registers
   as they were, which is how a sender sees that its message failed.
10. **Every waiting task has a channel to the task it waits for.** This
    is part of the state that the kernel checks at every entry
    (ADR 0010): the core is proven to keep it, and with the rule of item 3
    it means that at run time, too, every task waits for a more urgent
    one (REQ-IPC-004).

## Consequences

- A task cannot send to a less urgent task, in particular not a critical
  task to a less critical one. That direction uses notifications, which
  never make the sender wait (ADR 0016).
- Two tasks of the same priority cannot send to each other. One of them
  is the server and gets the more urgent priority.
- A client is delayed by its server and by the server's other clients.
  That is the usual cost of a server; how long a server may take is a
  matter of time budgets (ADR 0020).
- Four words are enough for a request and its answer in a sensor: a
  command and a value, a reading and its time. A product that needs more
  shares memory, and the kernel stays out of it. (The validator has the
  rule for shared memory; a description cannot declare any yet.)
- The kernel now validates three tables at boot (REQ-CFG-004).
- There is no time-out: a client waits as long as its server takes. The
  server is more urgent and at least as critical, so the client depends on
  it by design. A server that hangs without faulting is found by its
  time budget (ADR 0020), or by a watchdog (with the first real board).
- A server must not trust what a message says: the kernel guarantees who
  sent it and that a channel allows it, not that its four words make
  sense.
- A system call now passes six words where it passed three. The time of
  "sleep until" moved into the first two words of the message.
