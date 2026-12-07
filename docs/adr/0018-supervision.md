# ADR 0018: What a fault means is configuration, and only a supervisor restarts

Date: 2026-12-07. Status: accepted and built.

## TL;DR

For each task the description of a system says what a fault of that task means: only the task stops; the whole system goes to its safe state; or a named supervisor task is notified and may restart the task. The kernel carries this out and decides nothing: a restart is a seventh system call that only the supervisor of a task may make, and the safe state is a decision of the core that the shell hands to the board. The validator, proven, accepts a configuration only if no fault and no restart can stop or restart a task that is more critical than the task at fault. "A faulted task never runs again" becomes "not unless its supervisor restarts it", and that is proven.

## ELI5

When one job breaks, somebody has to decide what happens next. The plan says so in advance, for every job. For some jobs: nothing, the others carry on. For the most important ones: everybody stops and the machine goes to where it can hurt nobody. And some jobs have a minder, who hears a bell when the job has broken and may tell the referee "let it start over from the beginning". Only the minder may say that, and a minder is never less important than the job it minds.

## Context

Until now a task that faulted was stopped, the tasks that waited for it
continued with an error (ADR 0015), and that was all. A sensor needs more
than that in two directions. A fault of the task that performs the safety
function must not leave a device that looks alive and measures nothing: the
system has to go to its safe state. A fault of a communication stack must
not end communication for good: something has to be able to start it
again.

Both are policy, and a static microkernel has no policy of its own
(ADR 0003). What can be decided when the system is built belongs in the
configuration, where it is reviewed and checked (ADR 0011). What must be
decided while it runs, such as how often a task may be restarted before
giving up, belongs in a task.

ADR 0009 already says what any such policy must respect: the fault of a
task never stops or restarts a more critical one.

## Decision

1. **Every task says what its fault means.** In `system.toml`:
   `fault = "stop"` (also when nothing is said), `fault = "halt"`, or
   `fault = { task = "watch", bits = 0b1 }`. It becomes a field of the
   task's entry in the table of tasks.
2. **Every fault is treated alike.** A trap of the processor, a stack
   pointer that has left the stack, a system call that does not exist, a
   request that the configuration does not allow: each stops the task and
   releases whoever waits for it, and then what the task's entry says is
   done (REQ-SUP-001). There is one way to fault and one place in the
   core where it is dealt with.
3. **"Halt" is a decision of the core, carried out by the board.** The
   core's decision tells the shell to stop the system; the kernel hands
   control to `Board::halt`, where a product enters its safe state, and
   never returns to a task. It is the same exit as for a kernel fault or
   a corrupt kernel state (ADR 0010).
4. **A supervisor is told by a notification.** The entry names the
   supervisor and the notifications that are set for it, exactly as a
   signal would (ADR 0016) but without one: the fault of a task is not
   something the task is permitted to do. The supervisor learns which
   task has faulted from which notification the configuration gave it.
   It does not learn why.
5. **Only the supervisor restarts, and only a task that has faulted.** A
   seventh system call names a task. If the caller is its supervisor and
   the task has faulted, the task becomes runnable, with no notification
   kept for it, and the decision tells the shell to start it anew. If the
   task has not faulted, nothing happens. Any other caller is stopped,
   as for a message without a channel (REQ-SUP-002).
6. **A restarted task starts as it first started.** The shell prepares
   its registers again on its stack, as at boot: it starts at the first
   address of its code, and its start-up code sets up its variables
   (ADR 0014). To be able to do so, the kernel keeps the function that
   the board gave it for the first start (REQ-SUP-003).
7. **The validator holds the rule of ADR 0009.** A fault may mean the
   safe state only for a task that no other task is more critical than.
   A supervisor exists and is at least as critical as the task
   (REQ-CFG-009). The generator explains a refusal (REQ-CFG-010).
8. **There is no call for the safe state.** A supervisor that gives up
   stops itself, as any task can; if its own fault means the safe state,
   the system goes there. A supervisor whose fault means less cannot
   stop the system, and must not be able to.

## Consequences

- The kernel has no restart counter, no back-off and no notion of a
  task being "given up". The supervisor counts and decides; the scenario
  `supervisor` restarts once and gives up at the second fault.
- A faulted task is still contained. Proven: an entry leaves a faulted
  task as it was unless the event is the restart of that task by its own
  supervisor, which runs (`step_contains_faults`). Whether a task that
  keeps faulting should keep being restarted is the supervisor's
  judgement, and each restart costs the supervisor a system call.
- A restart renews what belongs to the task alone: its registers, its
  stack as far as the start needs it, and its variables. It does not
  renew what the task shares: a device is in whatever state the fault
  left it, memory shared with another task holds what was written, and a
  task that was waiting for the faulted one has already continued with
  an error. A driver must bring its device to a known state when it
  starts, first time or not.
- An interrupt line that was held back when its driver faulted stays
  held back until the restarted driver has it let through, which a
  driver does anyway once it has dealt with its device (ADR 0017).
- A task whose fault means the safe state can bring the system there at
  will, by faulting. That is what the entry says; it is why the validator
  allows it only to the most critical tasks, and why such a task must be
  one that is trusted with it.
- A task can be given a signal that sets the same notifications for a
  supervisor as a fault does, and so pretend that a task has faulted.
  Whether any task gets such a signal is a matter for the review of the
  configuration; the generator does not refuse it.
- A supervisor is told of a fault only while it is alive. A supervisor
  that has itself faulted hears nothing, and its tasks stay stopped;
  what its own fault means is in its own entry.
- Not here: a restart that the kernel makes by itself, a limit to how
  long a task may stay faulted, and supervision of deadlines. A task
  that runs for too long is stopped by its time budget (ADR 0020); one
  that stays silent is noticed by a task that waits for its sign of life
  with a time limit (ADR 0021), and a kernel that hangs by the watchdog.
- The start-up code's zeroing of variables is now tested: a restarted
  task finds a variable zero that it had changed (ADR 0014).
- The kernel has seven system calls. The table of tasks has one more
  field, which the validator judges.
