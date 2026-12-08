# ADR 0019: The core decides how deep the machine sleeps

Date: 2026-12-07. Status: accepted and built, on the emulated machines only.

## TL;DR

While no task runs, the machine should sleep as deep as it can. A machine lists its sleep states with the time that waking takes from each. A task says how long waking may take while it waits for a message, and its devices say in which states they work. At every kernel entry that leaves nothing to run, the proven core picks the deepest state that every waiting task allows and from which the processor is awake again before the next task is due, and sets the timer early by the time that waking takes. The core also says when nothing can ever run again; the shell used to guess that, and guessed wrong for a driver that waits for its device. The emulated machines save no energy: they show the decision. What it saves is measured when there is a real board.

## ELI5

When nobody has anything to do, the referee lets the lights go out. There is more than one way to do that. Dimming them can be undone at once. Switching off the whole building saves much more, but it takes a while until the lights are back. The referee picks the darkest way that still gets everybody up in time: it looks at when the next job has to start, and sets the alarm clock early by as long as the lights take to come back. Some jobs wait for a doorbell and say "I must be at the door within a second". While one of those waits, the lights are only dimmed.

## Context

A sensor spends nearly all of its time with nothing to do, so what it does
then decides how long its battery lasts. Until now DeRTOS let the processor
wait for the next interrupt with everything else switched on. Processors
offer deeper states, and each costs something: waking takes time, and some
devices stop working.

Which state is permitted depends on what the kernel knows: when the next
task is due, and what the tasks that wait are waiting for. A wrong choice
makes a task late (HAZ-03, HAZ-23). So the choice belongs in the proven
core and not in a board's idle loop (ADR 0001).

There is no real board yet: the user decided on 2026-12-07 that hardware
comes later. This step therefore builds the decision and its way through
the shell, and nothing that needs a measurement.

## Decision

1. **A sixth table lists the sleep states** of the machine, from the
   lightest: for each, how long the processor takes to wake from it, in
   clock ticks. Depth 0 is no entry: the processor waits, and wakes at
   once. Depth `k` is entry `k - 1`. The validator has nothing to check in
   it.
2. **A task has a depth** that it allows while it waits for a message. It
   is part of its entry in the task table and never changes. Only a task
   that waits for a message is asked. A task that sleeps until a time needs
   no say: the timer is set early for it (4). A task that waits for the
   answer of another task depends on what that task waits for.
3. **The core picks the deepest permitted depth** when a kernel entry
   leaves no task runnable: the greatest that no task which waits for a
   message allows less than, and from which waking takes less than the
   time that is left until the earliest wake-up time of the tasks. Without
   a wake-up time, time does not limit the depth.
4. **The timer is set early**, by the time that waking takes from the
   depth chosen. Waking must take strictly less than the time that is
   left, so the timer is always set for a time after the entry. The
   decision is taken anew at every entry, so after the early timer the
   rest of the time is spent in a lighter state.
5. **The core says when nothing can run again**: no task is runnable, none
   waits for a time, and none waits for a message while it has an entry in
   the interrupt table. Then the decision names no depth, and the shell
   hands control to the board as before. Until now the shell took "no task
   runnable and none sleeping" for this, which has been wrong since
   ADR 0017: a system whose only waiting task was a driver waiting for its
   device stopped instead of waiting. No scenario showed it, because the
   emulated UART answers at once. It was found while this step was
   designed.
6. **The shell passes the depth to the board** (`Board::idle`) at the end
   of every entry after which no task runs, after the timer is set. The
   processor then waits in the idle loop of its architecture as before;
   what that wait means is for the board to arrange. A board that does
   nothing only waits, which is always permitted.
7. **The generator works the depth of each task out.** A machine gives
   the waking time of each sleep state in microseconds, and for each
   device the deepest state in which it works. A task may give a
   `latency`, the longest that waking may take while it waits for a
   message, in microseconds. Its depth is the deepest state whose waking
   time, and that of every lighter state, is within its latency and in
   which all of its devices work. The table gets waking times in clock
   ticks, rounded up. A machine whose states are not ordered by waking time
   is refused.
8. **The emulated machines declare two sleep states**, with waking times
   of one and of five milliseconds, and a UART that works in the first
   only. The emulator waits in the same way whatever it is told. The
   numbers are chosen so that the scenarios show the decision; they are
   measured nowhere and say nothing about a real processor.

The shell now takes the six tables as one value (`Tables`).

## Consequences

- Proven in Lean (`Proofs/Idle.lean`, `Proofs/Kernel.lean`): the depth
  named is permitted and no permitted depth is deeper; the timer is set
  for a time after the entry and never later than the earliest wake-up
  time, earlier by exactly the waking time of the depth; and the kernel
  names no depth exactly when nothing can run again. The reference model
  and Kani state the same a second time; the scenario `sleep` shows it on
  three architectures, and every other scenario now shows the depth
  whenever nothing runs.
- A task can make the sleep lighter, never deeper. So no task can make
  another late through this table; it can cost energy. Which task may
  keep the machine how awake is a matter for the review of the
  configuration, and of time budgets (ADR 0020).
- The latency of a task counts only while that task waits for a message. A
  client that waits for the answer of a server is served as fast as the
  server allows: a server has to ask for what its clients need. The
  validator does not check this.
- A driver that sleeps until a time does not keep its device working. If
  the device must work meanwhile, the driver has to wait for a message.
  Waiting for a message and for a time at once was not possible when
  this was written, so such a driver needed a second task for the time;
  since ADR 0021 it waits for a message until its time.
- Reaching a deadline through a deep sleep takes more kernel entries: the
  early timer, and one for each lighter state that the rest of the time is
  spent in. On the emulator, where waking takes no time, a wait of ten
  milliseconds takes three entries instead of one. On a processor the wake
  itself uses most of the early time. Whether a short sleep is worth its
  entries is not asked: a shortest worthwhile time per state can be added
  to the table when measurements show the need.
- The sleep table and the depths of the devices are statements about the
  machine that DeRTOS cannot check. If waking takes longer than the table
  says, tasks are late by the difference. If a device does not work in a
  state in which the description says it does, its driver waits in vain.
  Both are checked by measurement on the first real board, and are listed
  as assumptions until then.
- Not built, and left for the first real board: what a board does in
  `Board::idle`, a clock that keeps counting in a deep sleep, what has to
  be restored after waking, and every number about energy.
- The kernel images grew by about 0.8 KiB; their budget is now 11 KiB.
- The kernel has seven system calls, and six tables of which the validator
  judges three.
