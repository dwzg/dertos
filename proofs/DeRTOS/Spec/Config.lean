import DeRTOS.Extracted.DertosCore

/-!
# Configuration specification

What it means for a static configuration to keep tasks apart, stated over
the task table, the region table and the channel table as plain lists. This file uses the data
types generated from `dertos-core` but none of its functions.
-/

namespace DeRTOS.Spec

open dertos_core.config

/-- The address `x` lies in the region. -/
def Contains (r : Region) (x : Nat) : Prop :=
  r.base.val ≤ x ∧ x < r.base.val + r.size.val

/-- The task that owns memory, unless the kernel does. -/
def ownerTask : Owner → Option Nat
  | .Kernel => none
  | .Task tid => some tid.val

/-- How critical task `tid` is. A task that does not exist counts as the
least critical; a configuration that names one is not valid anyway. -/
def criticalityOf (tasks : List TaskConfig) (tid : Nat) : Nat :=
  match tasks[tid]? with
  | some entry => entry.criticality.val
  | none => 0

/-- The region is a range of addresses that exists, and its owner exists.
Kernel memory is never shared. -/
def WellFormed (tasks : List TaskConfig) (r : Region) : Prop :=
  0 < r.size.val ∧ r.base.val + r.size.val ≤ 2 ^ 32 ∧
    match r.owner with
    | .Kernel => r.shared = false
    | .Task tid => tid.val < tasks.length

/-- The two ranges of addresses intersect. -/
def Overlap (a b : Region) : Prop :=
  a.base.val < b.base.val + b.size.val ∧ b.base.val < a.base.val + a.size.val

/-- `a` may overlap `b`: both belong to tasks, both are declared shared, and
`a` is writable only if its owner is at least as critical as the owner of
`b`. -/
def MayOverlap (tasks : List TaskConfig) (a b : Region) : Prop :=
  ∃ ta tb, ownerTask a.owner = some ta ∧ ownerTask b.owner = some tb ∧
    a.shared = true ∧ b.shared = true ∧
    (a.access = .ReadWrite → criticalityOf tasks tb ≤ criticalityOf tasks ta)

/-- Memory that can be written through `a` can be executed through `b`. -/
def Injects (a b : Region) : Prop :=
  a.access = .ReadWrite ∧ b.access = .ReadExecute ∧ Overlap a b

/-- `a` leaves `b` undisturbed: nothing written through `a` is executed
through `b`, and the two meet only if they have one owner or may overlap. -/
def Apart (tasks : List TaskConfig) (a b : Region) : Prop :=
  ¬ Injects a b ∧ (a.owner = b.owner ∨ ¬ Overlap a b ∨ MayOverlap tasks a b)

/-- The stack of task `tid` is a region of its own that it can write and
shares with nobody. -/
def HasStack (regions : List Region) (tid : Nat) (entry : TaskConfig) : Prop :=
  ∃ r, regions[entry.stack.val]? = some r ∧ ownerTask r.owner = some tid ∧
    r.access = .ReadWrite ∧ r.shared = false

/-- If `b` is more critical than `a`, then `a` is not more urgent than `b`.
A smaller number is a more urgent priority. -/
def Yields (a b : TaskConfig) : Prop :=
  a.criticality.val < b.criticality.val → b.priority.val ≤ a.priority.val

/-- A fault of the task stops or restarts no task that is more critical
than it. If its fault means the safe state of the system, no task is more
critical. If it has a supervisor, that task exists and is at least as
critical. -/
def FaultOk (tasks : List TaskConfig) (entry : TaskConfig) : Prop :=
  match entry.on_fault with
  | .Stop => True
  | .Halt => ∀ b ∈ tasks, b.criticality.val ≤ entry.criticality.val
  | .Report supervisor _ =>
    ∃ s, tasks[supervisor.val]? = some s ∧ entry.criticality.val ≤ s.criticality.val

/-- The budget of the task, if it has one, is more than nothing and no more
than its period. -/
def BudgetOk (entry : TaskConfig) : Prop :=
  ∀ b, entry.budget = some b → 0 < b.ticks.val ∧ b.ticks.val ≤ b.period.val

/-- Both tasks of the channel exist, and the receiver is more urgent than
the sender. A smaller number is a more urgent priority. -/
def ChannelOk (tasks : List TaskConfig) (c : Channel) : Prop :=
  ∃ sender receiver, tasks[c.from.val]? = some sender ∧ tasks[c.to.val]? = some receiver ∧
    receiver.priority.val < sender.priority.val

/-- A configuration that keeps every task from disturbing the kernel and
every more critical task. -/
structure Valid (tasks : List TaskConfig) (regions : List Region) (channels : List Channel) :
    Prop where
  -- Every region exists and has an owner that exists.
  wellFormed : ∀ r ∈ regions, WellFormed tasks r
  -- Every region leaves every other undisturbed.
  apart : ∀ a ∈ regions, ∀ b ∈ regions, Apart tasks a b
  -- Every task has a stack of its own.
  ownStack : ∀ (tid : Nat) (entry : TaskConfig), tasks[tid]? = some entry →
    HasStack regions tid entry
  -- Every task yields to every more critical task.
  yields : ∀ a ∈ tasks, ∀ b ∈ tasks, Yields a b
  -- The fault of a task stops or restarts no more critical task.
  faults : ∀ a ∈ tasks, FaultOk tasks a
  -- Every budget is one that can be kept.
  budgets : ∀ a ∈ tasks, BudgetOk a
  -- Every task sends only to more urgent tasks.
  channels : ∀ c ∈ channels, ChannelOk tasks c

/-- The addresses from `low` up to, but not including, `high` lie in the
stack of task `tid`. With `low = high`: that position does. -/
def StackHolds (tasks : List TaskConfig) (regions : List Region) (tid low high : Nat) : Prop :=
  ∃ entry stack, tasks[tid]? = some entry ∧ regions[entry.stack.val]? = some stack ∧
    stack.base.val ≤ low ∧ low ≤ high ∧ high ≤ stack.base.val + stack.size.val

end DeRTOS.Spec
