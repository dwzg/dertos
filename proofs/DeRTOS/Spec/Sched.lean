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

/-- Task `i` is the most urgent of the tasks that are `P`: it is `P`, no
task that is `P` is more urgent (priority 0 is the most urgent), and every
such task before it in the table is strictly less urgent. -/
def IsMostUrgent (P : Task → Prop) (tasks : List Task) (i : Nat) : Prop :=
  ∃ t, tasks[i]? = some t ∧ P t ∧
    ∀ j u, tasks[j]? = some u → P u →
      t.priority.val ≤ u.priority.val ∧ (j < i → t.priority.val < u.priority.val)

/-- The most urgent of the tasks that are `P`, or nothing when no task
is. -/
def MostUrgent (P : Task → Prop) (tasks : List Task) : Option Nat → Prop
  | none => ∀ t ∈ tasks, ¬ P t
  | some i => IsMostUrgent P tasks i

/-- The tasks among which the most urgent is looked for: the runnable
tasks, or the tasks that wait to send to `receiver`. -/
def Wanted : Option Aeneas.Std.Usize → Task → Prop
  | none => Runnable
  | some receiver => fun t => t.state = .Sending receiver

/-- The scheduler's answer for a task table: the most urgent runnable task,
which must run next, or nothing when no task is runnable. -/
abbrev PickNext (tasks : List Task) (next : Option Nat) : Prop :=
  MostUrgent Runnable tasks next

end DeRTOS.Spec
