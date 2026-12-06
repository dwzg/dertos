import DeRTOS.Extracted.DertosCore

/-!
# Timer specification

What tickless time keeping must do, stated over the task table as a plain
list. This file uses the data types generated from `dertos-core` but none of
its functions.
-/

namespace DeRTOS.Spec

open dertos_core.task

/-- When a task wants to be woken, if it is sleeping. -/
def wakeTime (t : Task) : Option Nat :=
  match t.state with
  | .Sleeping time => some time.val
  | _ => none

/-- The kernel's answer for when to wake up next: the earliest wake-up time of
any sleeping task, or nothing when no task is sleeping. -/
def NextDeadline (tasks : List Task) : Option Nat → Prop
  | none => ∀ t ∈ tasks, wakeTime t = none
  | some d =>
    (∃ t ∈ tasks, wakeTime t = some d) ∧ ∀ t ∈ tasks, ∀ u, wakeTime t = some u → d ≤ u

/-- A task after a timer expiry at time `now`: a sleeper whose time has come
becomes runnable, any other task is unchanged. -/
def wake (now : Nat) (t : Task) : Task :=
  match t.state with
  | .Sleeping time => if time.val ≤ now then { t with state := .Runnable } else t
  | _ => t

end DeRTOS.Spec
