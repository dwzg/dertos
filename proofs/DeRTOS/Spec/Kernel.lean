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

/-- The task table once an event has been applied to it. An event that names
a task outside the table changes nothing. -/
def apply (tasks : List Task) : kernel.Event → List Task
  | .Sleep tid wakeAt => tasks.modify tid.val ({ · with state := .Sleeping wakeAt })
  | .Fault tid => tasks.modify tid.val ({ · with state := .Faulted })
  | .Timer => tasks

/-- What one kernel entry at time `now` must achieve: the new task table is
the old one with the event applied and every due sleeper woken, and the
decision is the scheduler's answer and the next deadline for that new table. -/
structure Step (tasks : List Task) (event : kernel.Event) (now : Nat)
    (tasks' : List Task) (run wakeAt : Option Nat) : Prop where
  table : tasks' = (apply tasks event).map (wake now)
  run : PickNext tasks' run
  wakeAt : NextDeadline tasks' wakeAt

end DeRTOS.Spec
