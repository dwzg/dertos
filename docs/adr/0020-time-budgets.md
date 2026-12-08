# ADR 0020: A task that uses its time budget up has faulted

Date: 2026-12-07. Status: accepted and built, on the emulated machines only.

## TL;DR

A task may be given a budget: so much processor time in every period. The kernel charges the task that ran for the time since the kernel was last entered, and sets the timer so that it is entered when a budget ends. A task that still runs then has faulted, and what a fault means is already configuration (ADR 0018): the task is stopped, and its supervisor may restart it. A restarted task with nothing left starts when its period is over. All of this is decided in the proven core. What is proven is each kernel entry; that a task never gets more than its budget over a whole period follows from that by an argument that is written down here and not proven as one theorem.

## ELI5

Every player may hold the ball for a set time in each round. The referee looks at the clock whenever something happens, and takes that time off the player who had the ball. The referee also sets an alarm for the moment the time runs out. A player who still holds the ball when the alarm rings is sent off, exactly as for any other foul. The coach may send the player back in, but not before the next round begins.

## Context

Until now nothing limited how long a task runs. A task that loops for ever
keeps every less urgent task from running, for ever (HAZ-05, THR-04), and
keeps the machine awake (HAZ-24, THR-14). The validator's rule that a less
critical task is never more urgent than a more critical one (REQ-CFG-003)
keeps the damage below the faulty task's own criticality. It does nothing
for tasks of the same criticality, and nothing for the battery.

The kernel is tickless: it is entered for a trap and for the timer, and
the timer is set only for the earliest wake-up time. So a limit on
execution time needs two things that were not there: an account per task,
and a timer that is also set for the end of a budget.

## Decision

1. **A budget is two numbers in a task's entry**: so many ticks in every
   period of so many ticks. A task without one is not limited, as before.
   The validator, proven, accepts a budget only if it is at least one tick
   and no more than its period (REQ-CFG-012). In `system.toml` it is
   `budget = { time = 3000, period = 10000 }`, in microseconds; the
   generator rounds both up to ticks (REQ-CFG-013).
2. **The account is part of the task's state**: what is left, and when the
   period ends. A period begins when the task runs for the first time
   after the period before has ended, not at fixed times. A task that
   sleeps for a long time does not save anything up, and its first period
   begins when it first runs.
3. **The task that ran pays** (REQ-BUD-001). At every kernel entry, before
   anything else, the core charges the task that the scheduler selects in
   the table as it is found, for the time since the entry before. That is
   the task that ran: the proven state check (ADR 0010) has just confirmed
   that the task which ran is the one the scheduler selects. The shell
   passes the time of the entry before, which it already kept for that
   check.
4. **Running on with nothing left is a fault** (REQ-BUD-002). An entry
   that finds the task that ran with nothing left is dealt with as a fault
   of that task, whether the timer caused the entry or a call of the task.
   There is no second mechanism: the task is stopped, and its entry says
   whether that is all, whether the system goes to its safe state, or
   which supervisor is told (ADR 0018). Only the interrupt of a device is
   dealt with as itself: the task has not caused it, and the driver of
   the device must not lose it. The timer is then set for at once, so the
   next entry ends the task. A task therefore gives up the processor
   before its budget is used up: a budget is the time after which a task
   is wrong, not the time that it may fill.
5. **The timer ends a budget** (REQ-BUD-003). While a task with a budget
   runs, the timer is set for the earliest wake-up time, for the time at
   which the task will have nothing left, or for the end of its period,
   whichever comes first.
6. **A restart gives no time** (REQ-BUD-004). A task that is restarted
   with nothing left sleeps until its period ends. Otherwise a supervisor
   that restarts at once would give a looping task the processor again
   and again.

7. **A kernel entry is three steps in the core.** `bill` charges and says
   what the event is taken for (3, 4). `decide` is the kernel entry as it
   was before budgets: it applies the event and decides what is next. Then
   the timer is brought forward for the task that runs (5). `step` is
   these three, one after the other, and is what the shell calls.

### Why a call with nothing left is a fault too

The first design counted only a timer event as an overrun. A task with
nothing left could then run on by calling the kernel in a loop, on any
machine where the timer's interrupt does not come before the next
instruction of the task: the Cortex-M ports set a timer no closer than two
ticks. Every such entry would have dealt with the call and set the timer
again. So the rule does not depend on which trap comes first.

### Why a fault, and not waiting for the next period

The alternative is to make a task that has used its budget up wait until
its next period and then let it continue. That hides the overrun: a task
that needs more time than was planned for it is wrong, or the plan is, and
a safety function should learn of it. It would also be a new way for a
task to stop running, with its own rules for messages that wait for the
task. As a fault, an overrun uses what is there and proven: the clients of
the task are released, the supervisor is told, and the configuration says
what follows. A product that wants throttling can have it: a supervisor
that restarts the task gets exactly that, a fresh start at the next
period.

### Why the account lives in the task table

The alternative is a seventh table beside the tasks. The account changes
at every entry and belongs to one task, like its state and its
notifications; keeping it there needs no new argument to the core's
functions and no proof that two tables stay the same length.

## Consequences

- Proven in Lean (`Proofs/Budget.lean`, `Proofs/Kernel.lean`): charging
  changes nothing but the account of the task that ran; with nothing left
  every event but the interrupt of a device is taken for the fault of
  that task, and no event is while something is left;
  the timer is set no later than the earliest wake-up time and no later
  than the end of the running task's budget and period; with a valid
  budget that time is after the entry unless the task has nothing left in
  a period that still lasts; a restart with nothing left leaves the task
  sleeping until the end of its period. Fault containment and the
  consistency of the state hold as before, for the whole kernel entry.
  The scenario `budget` shows it on three architectures.
- The reference model states the same a second time. Kani compares it
  with the core for each of the three steps (7) and for all values, not
  for a kernel entry in one piece: there any event may turn out to be a
  fault, which took the solver five times as long. Since step 5.2 the
  second step is compared in its two halves for the same reason: what an
  event does to the tasks, and what is decided for the tasks that this
  leaves. That `step` and `decide` put their parts together as specified
  is proven in Lean, and the whole entry is
  compared with the model on the enumerated cases, on every target, and
  on random sequences of events.
- Not proven as one theorem: that a task runs for no more than its budget
  in any one period. The argument: within a period every tick that the
  task runs is taken from what is left (3); while it runs the timer comes
  no later than when nothing is left (5); and at that entry it is stopped
  (4). What is left over is the time that the shell needs from the timer's
  interrupt to the kernel's reading of the clock, a few instructions, and
  the interrupts of devices that find the task with nothing left: each is
  served, the timer is set for at once, and there are no more of them
  than interrupt lines, because the kernel holds a line back until its
  owner has it let through (ADR 0017).
- The time that the kernel itself needs for an entry is charged to the task
  that runs next, not to the task that caused the entry, where the clock
  keeps counting while the kernel runs. A task that is interrupted often
  by the devices of others pays for part of that. On the emulated
  Cortex-M machines the clock stops while the kernel runs, and that time
  is charged to nobody. Budgets are therefore upper limits for the
  planning of a system, not measurements.
- A budget limits one task. Whether all the budgets of a system fit, so
  that every task meets its deadline, is a calculation over the
  configuration that is not done here.
- REQ-CFG-003 stays as it is. With budgets it could be relaxed, so that a
  less critical task may be more urgent if its budget is small enough.
  That needs the calculation of the point before, and is left open.
- The account has no invalid form: a flipped bit in it is not noticed by
  the state check (ADR 0010). It gives a task more or less time than its
  budget until its period ends, and a flipped bit in the end of the period
  can make that long. (Since ADR 0024 the account is kept twice, and a
  changed bit halts the system: HAZ-08.)
- A task without a budget is as unlimited as before. The watchdog, which
  catches a kernel that no longer runs, needs hardware and comes with it.
- The kernel images grow by about 1 KiB, most of it arithmetic with
  64-bit times on 32-bit processors. The limit that `cargo xtask size`
  checks is now 12 KiB.
