import DeRTOS.Spec.Config
import DeRTOS.Spec.Sched
import DeRTOS.Spec.Timer

/-!
# Kernel specification

What one entry into the kernel must do. This file uses the data types
generated from `dertos-core` but none of its functions.
-/

namespace DeRTOS.Spec

open Aeneas.Std
open dertos_core dertos_core.task dertos_core.config

/-- The event a system call stands for: 0 is "sleep until", 1 "send", 2
"receive", 3 "reply"; every other number is a fault of the caller. -/
def decode (tid : Usize) (number : U32) (partner : Usize) (time : U64) : kernel.Event :=
  if number.val = 0 then .Sleep tid time
  else if number.val = 1 then .Send tid partner
  else if number.val = 2 then .Receive tid
  else if number.val = 3 then .Reply tid partner
  else .Fault tid

/-- Task `tid` is in the table and runnable. Only such a task can cause an
event. -/
def Runs (tasks : List Task) (tid : Nat) : Prop :=
  ∃ t, tasks[tid]? = some t ∧ Runnable t

/-- The task with another state. -/
def setState (state : TaskState) (t : Task) : Task := { t with state := state }

/-- The task that a task in this state waits for: the one it has sent a
message to, until that one has answered. -/
def partnerOf : TaskState → Option Nat
  | .Sending partner => some partner.val
  | .Awaiting partner => some partner.val
  | _ => none

/-- The task that a task waits for. -/
def waitsFor (t : Task) : Option Nat := partnerOf t.state

/-- There is a channel from task `sender` to task `receiver`. -/
def Permitted (channels : List Channel) (sender receiver : Nat) : Prop :=
  ∃ c ∈ channels, c.from.val = sender ∧ c.to.val = receiver

open Classical in
/-- A task once task `tid` has been stopped: if it waited for that task, it
continues. -/
noncomputable def release (tid : Nat) (t : Task) : Task :=
  if waitsFor t = some tid then setState .Runnable t else t

/-- The table once task `tid` has been stopped: it has faulted, and no task
waits for it any more. -/
noncomputable def stop (tasks : List Task) (tid : Nat) : List Task :=
  (tasks.modify tid (setState .Faulted)).map (release tid)

/-- A table and the message to hand over, from the first task to the
second. -/
abbrev Outcome := List Task × Option (Nat × Nat)

open Classical in
/-- Task `tid` sends to task `partner`. Without a channel, the sender is stopped.
If the receiver waits for a message, it gets this one and continues, and the
sender waits for the answer. If the receiver has faulted, nothing happens:
the message has failed. Otherwise the sender waits until its message is
taken. -/
noncomputable def send (tasks : List Task) (channels : List Channel) (tid partner : Usize) :
    Outcome :=
  match tasks[partner.val]? with
  | some receiver =>
    if Permitted channels tid.val partner.val then
      match receiver.state with
      | .Receiving =>
        ((tasks.modify partner.val (setState .Runnable)).modify tid.val
            (setState (.Awaiting partner)),
          some (tid.val, partner.val))
      | .Faulted => (tasks, none)
      | _ => (tasks.modify tid.val (setState (.Sending partner)), none)
    else (stop tasks tid.val, none)
  | none => (stop tasks tid.val, none)

/-- Task `tid` asks for a message. It gets the one of the most urgent task
whose message to it has not been taken, and that task then waits for the
answer. If there is none, task `tid` waits. -/
def Received (tasks : List Task) (tid : Usize) (outcome : Outcome) : Prop :=
  ∃ sender, MostUrgent (fun t => t.state = .Sending tid) tasks sender ∧
    match sender with
    | some from_ =>
      outcome = (tasks.modify from_ (setState (.Awaiting tid)), some (from_, tid.val))
    | none => outcome = (tasks.modify tid.val (setState .Receiving), none)

open Classical in
/-- Task `tid` answers task `partner`, which continues if it waits for that
answer. If it does not, the task that answers is stopped. -/
noncomputable def reply (tasks : List Task) (tid partner : Usize) : Outcome :=
  match tasks[partner.val]? with
  | some client =>
    if client.state = .Awaiting tid then
      (tasks.modify partner.val (setState .Runnable), some (tid.val, partner.val))
    else (stop tasks tid.val, none)
  | none => (stop tasks tid.val, none)

/-- The task that an event comes from. The timer's event comes from none. -/
def source : kernel.Event → Option Nat
  | .Timer => none
  | .Sleep tid _ => some tid.val
  | .Send tid _ => some tid.val
  | .Receive tid => some tid.val
  | .Reply tid _ => some tid.val
  | .Fault tid => some tid.val

/-- What an event does to the task table when the task that it comes from
is runnable, and the message that it hands over. -/
def Caused (tasks : List Task) (channels : List Channel) (outcome : Outcome) :
    kernel.Event → Prop
  | .Timer => outcome = (tasks, none)
  | .Sleep tid wakeAt => outcome = (tasks.modify tid.val (setState (.Sleeping wakeAt)), none)
  | .Send tid partner => outcome = send tasks channels tid partner
  | .Receive tid => Received tasks tid outcome
  | .Reply tid partner => outcome = reply tasks tid partner
  | .Fault tid => outcome = (stop tasks tid.val, none)

/-- What an event does to the task table, and the message that it hands
over. Only a runnable task can cause an event: one that comes from any
other task, or from a task outside the table, does nothing. -/
def Applied (tasks : List Task) (channels : List Channel) (outcome : Outcome)
    (event : kernel.Event) : Prop :=
  ((∀ tid, source event = some tid → Runs tasks tid) → Caused tasks channels outcome event) ∧
    ((∃ tid, source event = some tid ∧ ¬ Runs tasks tid) → outcome = (tasks, none))

/-- What one kernel entry at time `now` must achieve: the new task table is
the old one with the event applied and every due sleeper woken, the message
handed over is the one of the event, and the decision is the scheduler's
answer and the next deadline for that new table. -/
structure Step (tasks : List Task) (channels : List Channel) (event : kernel.Event) (now : Nat)
    (tasks' : List Task) (run wakeAt : Option Nat) (deliver : Option (Nat × Nat)) : Prop where
  table : ∃ applied, Applied tasks channels (applied, deliver) event ∧
    tasks' = applied.map (wake now)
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
code for the kind of state, the time until which the task sleeps, and the
task that it waits for. The six codes differ from each other in four bits. -/
def stored : TaskState → Stored
  | .Runnable => { kind := 15#u8, time := 0#u64, partner := 0#usize }
  | .Sleeping wakeAt => { kind := 51#u8, time := wakeAt, partner := 0#usize }
  | .Faulted => { kind := 85#u8, time := 0#u64, partner := 0#usize }
  | .Receiving => { kind := 60#u8, time := 0#u64, partner := 0#usize }
  | .Sending partner => { kind := 90#u8, time := 0#u64, partner := partner }
  | .Awaiting partner => { kind := 102#u8, time := 0#u64, partner := partner }

/-- Every task that waits for a task has a channel to it. -/
def WaitsPermitted (tasks : List Task) (channels : List Channel) : Prop :=
  ∀ (i : Nat) (t : Task) (partner : Nat), tasks[i]? = some t →
    waitsFor t = some partner → Permitted channels i partner

/-- A state in which a kernel entry at time `last` can have left the kernel:
no task sleeps until a time before `last`, every task that waits for a task
has a channel to it, and `current` is the scheduler's answer for the task
table. -/
structure Consistent (tasks : List Task) (channels : List Channel) (current : Option Nat)
    (last : Nat) : Prop where
  settled : ∀ t ∈ tasks, ∀ w, wakeTime t = some w → last ≤ w
  permitted : WaitsPermitted tasks channels
  current : PickNext tasks current

end DeRTOS.Spec
