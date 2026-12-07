import DeRTOS.Extracted.DertosCore

/-!
# Specification of time budgets

A task may have a budget: so many ticks of processor time in every period
of so many ticks. A period begins when the task runs for the first time
after the period before has ended. The kernel charges the task that ran for
the time between two entries, and has itself entered again no later than
when the task that runs has nothing left, or its period ends.
-/

open Aeneas Aeneas.Std
open dertos_core dertos_core.task dertos_core.config

namespace DeRTOS.Spec

/-- The time `length` after `time`, or the last time there is. -/
def after (time length : Nat) : Nat := min (time + length) U64.max

/-- What a task that is allowed `allowed` has at `time`: how much it may
still use, and until when. If its period is over, a new one begins at
`time`, with the whole budget. -/
def account (t : Task) (allowed : Budget) (time : Nat) : Nat × Nat :=
  if t.until.val ≤ time then (allowed.ticks.val, after time allowed.period.val)
  else (t.left.val, t.until.val)

/-- The task `t'` is the task `t` after it has run from `last` to `now`:
nothing but its account has changed, and a task without a budget not at
all. Its period is the one in which it began to run, and of what it had
then, the time that it ran is gone. -/
def Charged (last now : Nat) (t t' : Task) : Prop :=
  match t.budget with
  | none => t' = t
  | some allowed =>
    ∃ left ending : U64, t' = { t with left := left, «until» := ending } ∧
      left.val = (account t allowed last).1 - (now - last) ∧
      ending.val = (account t allowed last).2

/-- The table `charged` is the table `tasks` after task `ran` has run from
`last` to `now`: that task is charged, and no other task has changed. -/
def Billed (tasks : List Task) (ran : Option Nat) (last now : Nat) (charged : List Task) :
    Prop :=
  match ran with
  | none => charged = tasks
  | some tid =>
    match tasks[tid]? with
    | none => charged = tasks
    | some t => ∃ t', Charged last now t t' ∧ charged = tasks.set tid t'

/-- The task has a budget, and nothing left of it. -/
def Spent (t : Task) : Prop := t.budget.isSome = true ∧ t.left.val = 0

instance (t : Task) : Decidable (Spent t) := by
  unfold Spent
  infer_instance

/-- Task `tid` has a budget, and nothing left of it. -/
def Overdrawn (tasks : List Task) (tid : Nat) : Prop :=
  ∃ t, tasks[tid]? = some t ∧ Spent t

/-- The time by which the kernel must be entered again if the task runs
from `now` on: when it has nothing left, or when its period ends, whichever
is first. Nothing for a task without a budget. -/
def expiryOf (now : Nat) (t : Task) : Option Nat :=
  t.budget.map fun allowed =>
    min (after now (account t allowed now).1) (account t allowed now).2

/-- That time for task `tid` of the table. -/
def Expiry (tasks : List Task) (tid now : Nat) : Option Nat :=
  tasks[tid]?.bind (expiryOf now)

end DeRTOS.Spec
