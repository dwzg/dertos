import DeRTOS.Spec.Timer

/-!
# Idle specification

What the processor must do while no task runs, stated over the tables as
plain lists. This file uses the data types generated from `dertos-core` but
none of its functions.

A machine can sleep in several states, which the sleep table lists from the
lightest. Depth 0 is no sleep state: the processor waits with everything
else on, and wakes at once. Depth `k + 1` is the state of entry `k`.
-/

namespace DeRTOS.Spec

open dertos_core.task dertos_core.config

/-- How long the processor takes to wake from depth `depth`, if the machine
can sleep that deep. -/
def wakeOf (sleeps : List SleepState) : Nat → Option Nat
  | 0 => some 0
  | k + 1 => sleeps[k]?.map (·.wake.val)

/-- Every task that waits for a message tolerates that the machine sleeps
`depth` deep. -/
def Tolerated (tasks : List Task) (depth : Nat) : Prop :=
  ∀ t ∈ tasks, t.state = .Receiving → depth ≤ t.depth.val

/-- Waking that takes `wake` is over before the time that is left has
passed. Without a wake-up time, all the time there is is left. -/
def InTime (wake : Nat) : Option Nat → Prop
  | none => True
  | some left => wake < left

/-- The processor may sleep `depth` deep: it only waits, or the machine has
a sleep state of that depth, which every task that waits for a message
tolerates and from which the processor wakes in time. -/
def MaySleep (tasks : List Task) (sleeps : List SleepState) (spare : Option Nat)
    (depth : Nat) : Prop :=
  depth = 0 ∨ (Tolerated tasks depth ∧ ∃ wake, wakeOf sleeps depth = some wake ∧ InTime wake spare)

/-- The processor may sleep `depth` deep, and no deeper. -/
def Deepest (tasks : List Task) (sleeps : List SleepState) (spare : Option Nat)
    (depth : Nat) : Prop :=
  MaySleep tasks sleeps spare depth ∧ ∀ d, MaySleep tasks sleeps spare d → d ≤ depth

/-- A device can make a task runnable: a task that waits for a message has
an interrupt. -/
def Expected (tasks : List Task) (interrupts : List Interrupt) : Prop :=
  ∃ e ∈ interrupts, ∃ t, tasks[e.owner.val]? = some t ∧ t.state = .Receiving

/-- The timer is set early by the time that waking takes: for the time
`alarm`, from which waking is over exactly at the wake-up time `due`. Without
a wake-up time, the timer is not set. -/
def Early (wake : Nat) : Option Nat → Option Nat → Prop
  | none, none => True
  | some due, some alarm => alarm + wake = due
  | _, _ => False

/-- What the kernel must decide at time `now` while no task runs, when the
earliest wake-up time of the tasks is `due`.

If no task waits for a time, and none for a message that an interrupt of its
own can bring, no task can run again: there is no depth. Otherwise the
processor sleeps as deep as it may and no deeper, with what is left until
`due` as the time in which it must wake, and the timer is set early by the
time that waking takes from that depth. -/
def Rest (tasks : List Task) (interrupts : List Interrupt) (sleeps : List SleepState)
    (due : Option Nat) (now : Nat) : Option Nat → Option Nat → Prop
  | none, alarm => due = none ∧ ¬ Expected tasks interrupts ∧ alarm = none
  | some depth, alarm =>
    (due = none → Expected tasks interrupts) ∧
      Deepest tasks sleeps (due.map (· - now)) depth ∧
      ∃ wake, wakeOf sleeps depth = some wake ∧ Early wake due alarm

end DeRTOS.Spec
