import DeRTOS.Extracted.DertosCore

/-!
# Scheduler specification

What the scheduler must do, stated over the task table as a plain list. This
file uses the data types generated from `dertos-core` but none of its
functions.
-/

namespace DeRTOS.Spec

open dertos_core.task

/-- The scheduler may select this task. -/
def Runnable (t : Task) : Prop := t.state = TaskState.Runnable

/-- Task `i` is the one that must run next: it is runnable, no runnable task
is more urgent (priority 0 is the most urgent), and every runnable task
before it in the table is strictly less urgent. -/
def IsNext (tasks : List Task) (i : Nat) : Prop :=
  ∃ t, tasks[i]? = some t ∧ Runnable t ∧
    ∀ j u, tasks[j]? = some u → Runnable u →
      t.priority.val ≤ u.priority.val ∧ (j < i → t.priority.val < u.priority.val)

/-- The scheduler's answer for a task table: the task that must run next, or
nothing when no task is runnable. -/
def PickNext (tasks : List Task) : Option Nat → Prop
  | none => ∀ t ∈ tasks, ¬ Runnable t
  | some i => IsNext tasks i

end DeRTOS.Spec
