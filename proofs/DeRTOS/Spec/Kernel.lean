import DeRTOS.Spec.Sched
import DeRTOS.Spec.Timer

/-!
# Kernel specification

What one entry into the kernel must do. This file uses the data types
generated from `dertos-core` but none of its functions.
-/

namespace DeRTOS.Spec

open Aeneas.Std
open dertos_core dertos_core.task

/-- The event a system call stands for. System call 0 is "sleep until"; every
other number is a fault of the caller. -/
def decode (tid : Usize) (number : U32) (argument : U64) : kernel.Event :=
  if number.val = 0 then .Sleep tid argument else .Fault tid

/-- A task once a change to `state` has been requested in its name. Only a
runnable task can make a request; for any other task nothing changes. -/
def request (state : TaskState) (t : Task) : Task :=
  match t.state with
  | .Runnable => { t with state := state }
  | _ => t

/-- The task table once an event has been applied to it. An event that names
a task outside the table changes nothing. -/
def apply (tasks : List Task) : kernel.Event → List Task
  | .Sleep tid wakeAt => tasks.modify tid.val (request (.Sleeping wakeAt))
  | .Fault tid => tasks.modify tid.val (request .Faulted)
  | .Timer => tasks

/-- What one kernel entry at time `now` must achieve: the new task table is
the old one with the event applied and every due sleeper woken, and the
decision is the scheduler's answer and the next deadline for that new table. -/
structure Step (tasks : List Task) (event : kernel.Event) (now : Nat)
    (tasks' : List Task) (run wakeAt : Option Nat) : Prop where
  table : tasks' = (apply tasks event).map (wake now)
  run : PickNext tasks' run
  wakeAt : NextDeadline tasks' wakeAt

/-- What a kernel entry must never do: it leaves every faulted task exactly
as it was, and the task it selects, if any, is runnable. Together: a faulted
task never runs again. -/
structure Contained (tasks tasks' : List Task) (run : Option Nat) : Prop where
  faulted : ∀ (i : Nat) (t : Task),
    tasks[i]? = some t → t.state = .Faulted → tasks'[i]? = some t
  run : ∀ (i : Nat), run = some i → ∃ t, tasks'[i]? = some t ∧ Runnable t

/-- The form in which the kernel keeps a task state between two entries: a
code for the kind of state, and the time until which the task sleeps. The
three codes differ from each other in four bits. -/
def stored : TaskState → Stored
  | .Runnable => { kind := 15#u8, time := 0#u64 }
  | .Sleeping wakeAt => { kind := 51#u8, time := wakeAt }
  | .Faulted => { kind := 85#u8, time := 0#u64 }

/-- A state in which a kernel entry at time `last` can have left the kernel:
no task sleeps until a time before `last`, and `current` is the scheduler's
answer for the task table. -/
structure Consistent (tasks : List Task) (current : Option Nat) (last : Nat) : Prop where
  settled : ∀ t ∈ tasks, ∀ w, wakeTime t = some w → last ≤ w
  current : PickNext tasks current

end DeRTOS.Spec
