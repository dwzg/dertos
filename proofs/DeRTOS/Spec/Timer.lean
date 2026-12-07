import DeRTOS.Extracted.DertosCore

/-!
# Timer specification

What tickless time keeping must do, stated over the task table as a plain
list. This file uses the data types generated from `dertos-core` but none of
its functions.
-/

namespace DeRTOS.Spec

open dertos_core.task

/-- When a task runs again by itself, if it waits for a time: when it sleeps,
and when it waits for a message with a time limit. -/
def wakeTime (t : Task) : Option Nat :=
  match t.state with
  | .Sleeping time => some time.val
  | .Receiving (some time) => some time.val
  | _ => none

/-- The task waits for a message, with a time limit or without. -/
def Listens (t : Task) : Prop := ∃ limit, t.state = .Receiving limit

/-- The kernel's answer for when to wake up next: the earliest wake-up time of
any task that waits for a time, or nothing when no task does. -/
def NextDeadline (tasks : List Task) : Option Nat → Prop
  | none => ∀ t ∈ tasks, wakeTime t = none
  | some d =>
    (∃ t ∈ tasks, wakeTime t = some d) ∧ ∀ t ∈ tasks, ∀ u, wakeTime t = some u → d ≤ u

/-- A task after a timer expiry at time `now`: one that waits for a time
which has come becomes runnable, any other task is unchanged. -/
def wake (now : Nat) (t : Task) : Task :=
  match wakeTime t with
  | some time => if time ≤ now then { t with state := .Runnable } else t
  | none => t

end DeRTOS.Spec
