import DeRTOS.Spec.Config
import DeRTOS.Spec.Budget
import DeRTOS.Spec.Idle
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
"receive", 3 "reply", 4 "notify", 5 "enable", 6 "restart", 7 "receive
until"; every other number is a fault of the caller. `word` is the
notifications of "notify" and the interrupt line of "enable". -/
def decode (tid : Usize) (number : U32) (partner : Usize) (word : U32) (time : U64) :
    kernel.Event :=
  if number.val = 0 then .Sleep tid time
  else if number.val = 1 then .Send tid partner
  else if number.val = 2 then .Receive tid none
  else if number.val = 7 then .Receive tid (some time)
  else if number.val = 3 then .Reply tid partner
  else if number.val = 4 then .Notify tid partner word
  else if number.val = 5 then .Enable tid word
  else if number.val = 6 then .Restart tid partner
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

/-- A signal lets task `sender` set all of the notifications `bits` for
task `receiver`. -/
def Allowed (signals : List Signal) (sender receiver : Nat) (bits : U32) : Prop :=
  ∃ s ∈ signals, s.from.val = sender ∧ s.to.val = receiver ∧ bits &&& s.bits = bits

/-- The task with the notifications `bits` set as well. -/
def notified (bits : U32) (t : Task) : Task := { t with pending := t.pending ||| bits }

/-- The task once it has taken its notifications. -/
def heard (t : Task) : Task := { t with pending := 0#u32 }

/-- A table and what else the shell does: it hands something to a task,
lets an interrupt through again, starts a task anew, or stops the system. -/
abbrev Outcome := List Task × kernel.Effect

/-- The notifications `bits` are set for task `receiver`, which is in
`state`. If it waits for a message, it gets them and continues. If it has
faulted, nothing happens. Otherwise they are kept for it. -/
def setBits (tasks : List Task) (receiver : Usize) (bits : U32) : TaskState → Outcome
  | .Receiving _ => (tasks.modify receiver.val (setState .Runnable), .Notification receiver bits)
  | .Faulted => (tasks, .Nothing)
  | _ => (tasks.modify receiver.val (notified bits), .Nothing)

/-- What the table says about interrupt `line`: its first entry for that
line. -/
def entryOf (interrupts : List Interrupt) (line : U32) : Option Interrupt :=
  interrupts.find? (fun entry => entry.line = line)

/-- What the fault of a task means, once the task has been stopped: nothing
more, the safe state of the system, or notifications for its supervisor. A
supervisor that is not in the table, or no notification, is nothing more. -/
def reported (tasks : List Task) : OnFault → Outcome
  | .Stop => (tasks, .Nothing)
  | .Halt => (tasks, .Halt)
  | .Report supervisor bits =>
    match tasks[supervisor.val]? with
    | some s => if bits ≠ 0#u32 then setBits tasks supervisor bits s.state else (tasks, .Nothing)
    | none => (tasks, .Nothing)

/-- Task `tid` is stopped, and what its fault means is done. -/
noncomputable def faulted (tasks : List Task) (tid : Nat) : Outcome :=
  match tasks[tid]? with
  | some t => reported (stop tasks tid) t.on_fault
  | none => (tasks, .Nothing)

/-- The supervisor of a task: the task that is told of its faults, and may
restart it. -/
def supervisorOf (t : Task) : Option Nat :=
  match t.on_fault with
  | .Report supervisor _ => some supervisor.val
  | _ => none

/-- The task once it has been restarted: with no notification, and
runnable, unless it has a budget and nothing left of it. Then it sleeps
until its period is over. -/
def restarted (t : Task) : Task :=
  { t with state := if Spent t then .Sleeping t.until else .Runnable, pending := 0#u32 }

open Classical in
/-- Task `tid` restarts task `partner`. If it is not the supervisor of that
task, it is stopped. Otherwise the task starts anew if it has faulted, and
is left alone if it has not. -/
noncomputable def restart (tasks : List Task) (tid partner : Usize) : Outcome :=
  match tasks[partner.val]? with
  | some t =>
    if supervisorOf t = some tid.val then
      if t.state = .Faulted then (tasks.modify partner.val restarted, .Restart partner)
      else (tasks, .Nothing)
    else faulted tasks tid.val
  | none => faulted tasks tid.val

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
      | .Receiving _ =>
        ((tasks.modify partner.val (setState .Runnable)).modify tid.val
            (setState (.Awaiting partner)),
          .Message tid partner)
      | .Faulted => (tasks, .Nothing)
      | _ => (tasks.modify tid.val (setState (.Sending partner)), .Nothing)
    else faulted tasks tid.val
  | none => faulted tasks tid.val

/-- Task `tid` asks for a message. If it has notifications that it has not
taken, it gets all of them. If not, it gets the message of the most urgent
task whose message to it has not been taken, and that task then waits for
the answer. If there is none, task `tid` waits: until the time `limit`, if
that is one. -/
def Received (tasks : List Task) (tid : Usize) (limit : Option U64) (outcome : Outcome) :
    Prop :=
  ∃ t, tasks[tid.val]? = some t ∧
    if t.pending = 0#u32 then
      ∃ sender : Option Usize,
        MostUrgent (fun t => t.state = .Sending tid) tasks (sender.map (·.val)) ∧
          match sender with
          | some sender =>
            outcome = (tasks.modify sender.val (setState (.Awaiting tid)), .Message sender tid)
          | none => outcome = (tasks.modify tid.val (setState (.Receiving limit)), .Nothing)
    else outcome = (tasks.modify tid.val heard, .Notification tid t.pending)

open Classical in
/-- Task `tid` answers task `partner`, which continues if it waits for that
answer. If it does not, the task that answers is stopped. -/
noncomputable def reply (tasks : List Task) (tid partner : Usize) : Outcome :=
  match tasks[partner.val]? with
  | some client =>
    if client.state = .Awaiting tid then
      (tasks.modify partner.val (setState .Runnable), .Message tid partner)
    else faulted tasks tid.val
  | none => faulted tasks tid.val

open Classical in
/-- Task `tid` sets the notifications `bits` for task `partner`. Without a
signal that lets it set all of them, or with none to set, it is stopped.
Otherwise they are set for that task. -/
noncomputable def notify (tasks : List Task) (signals : List Signal) (tid partner : Usize)
    (bits : U32) : Outcome :=
  match tasks[partner.val]? with
  | some receiver =>
    if bits ≠ 0#u32 ∧ Allowed signals tid.val partner.val bits then
      setBits tasks partner bits receiver.state
    else faulted tasks tid.val
  | none => faulted tasks tid.val

/-- A device raises interrupt `line`. The notifications that the table
gives the line are set for the task that it belongs to. A line that the
table does not have, or gives to no task or no notification, changes
nothing. -/
def interrupt (tasks : List Task) (interrupts : List Interrupt) (line : U32) : Outcome :=
  match entryOf interrupts line with
  | some entry =>
    match tasks[entry.owner.val]? with
    | some owner =>
      if entry.bits ≠ 0#u32 then setBits tasks entry.owner entry.bits owner.state
      else (tasks, .Nothing)
    | none => (tasks, .Nothing)
  | none => (tasks, .Nothing)

/-- Task `tid` asks for interrupt `line` to be let through again. If the
line is not its own, it is stopped. -/
noncomputable def enable (tasks : List Task) (interrupts : List Interrupt) (tid : Usize)
    (line : U32) : Outcome :=
  match entryOf interrupts line with
  | some entry =>
    if entry.owner = tid then (tasks, .Enable line) else faulted tasks tid.val
  | none => faulted tasks tid.val

/-- The task that an event comes from. The timer's event and an interrupt
come from none. -/
def source : kernel.Event → Option Nat
  | .Timer => none
  | .Interrupt _ => none
  | .Sleep tid _ => some tid.val
  | .Send tid _ => some tid.val
  | .Receive tid _ => some tid.val
  | .Reply tid _ => some tid.val
  | .Notify tid _ _ => some tid.val
  | .Enable tid _ => some tid.val
  | .Restart tid _ => some tid.val
  | .Fault tid => some tid.val

/-- What an event does to the task table when the task that it comes from
is runnable, and what else it has the shell do. -/
def Caused (tasks : List Task) (channels : List Channel) (signals : List Signal)
    (interrupts : List Interrupt) (outcome : Outcome) : kernel.Event → Prop
  | .Timer => outcome = (tasks, .Nothing)
  | .Interrupt line => outcome = interrupt tasks interrupts line
  | .Sleep tid wakeAt =>
    outcome = (tasks.modify tid.val (setState (.Sleeping wakeAt)), .Nothing)
  | .Send tid partner => outcome = send tasks channels tid partner
  | .Receive tid limit => Received tasks tid limit outcome
  | .Reply tid partner => outcome = reply tasks tid partner
  | .Notify tid partner bits => outcome = notify tasks signals tid partner bits
  | .Enable tid line => outcome = enable tasks interrupts tid line
  | .Restart tid partner => outcome = restart tasks tid partner
  | .Fault tid => outcome = faulted tasks tid.val

/-- What an event does to the task table, and what else it has the shell
do. Only a runnable task can cause an event: one that comes from any other
task, or from a task outside the table, does nothing. -/
def Applied (tasks : List Task) (channels : List Channel) (signals : List Signal)
    (interrupts : List Interrupt) (outcome : Outcome) (event : kernel.Event) : Prop :=
  ((∀ tid, source event = some tid → Runs tasks tid) →
      Caused tasks channels signals interrupts outcome event) ∧
    ((∃ tid, source event = some tid ∧ ¬ Runs tasks tid) → outcome = (tasks, .Nothing))

/-- An event that the task that ran has not caused, and that the timer has
not caused for it: the interrupt of a device. -/
def Foreign : kernel.Event → Prop
  | .Interrupt _ => True
  | _ => False

/-- What the kernel takes an event for when task `ran` has run until now. If
that task has a budget and nothing left of it, the event is its fault,
whether it is the timer or a call of the task: it has run on with nothing
left. Only the interrupt of a device is still what it is, and so is every
event while something is left. -/
def Overrun (tasks : List Task) (ran : Option Nat) (event taken : kernel.Event) : Prop :=
  (∃ tid : Usize, ¬ Foreign event ∧ ran = some tid.val ∧ Overdrawn tasks tid.val ∧
      taken = .Fault tid) ∨
    (taken = event ∧ (¬ Foreign event → ∀ tid, ran = some tid → ¬ Overdrawn tasks tid))

/-- The earlier of two times, of which either may be none. -/
def sooner : Option Nat → Option Nat → Option Nat
  | some a, some b => some (min a b)
  | some a, none => some a
  | none, b => b

/-- The timer and the sleep that a kernel entry at time `now` must decide
for the task table that it leaves. While a task runs, the timer is set for
the earliest wake-up time of the tasks, or for the time by which the task
has used its budget up or its period ends, if that is earlier, and the
processor does not sleep. While none runs, both are what `Rest` says. -/
def Timed (tasks : List Task) (interrupts : List Interrupt) (sleeps : List SleepState)
    (now : Nat) (run wakeAt sleep : Option Nat) : Prop :=
  ∃ due, NextDeadline tasks due ∧
    match run with
    | some tid => wakeAt = sooner due (Expiry tasks tid now) ∧ sleep = some 0
    | none => Rest tasks interrupts sleeps due now sleep wakeAt

/-- What one kernel entry at time `now` must achieve, when the entry before
was at time `last`: the new task table is the old one with the task charged
that the scheduler had selected and that has run since, the event applied,
or the fault of that task if it has used its budget up and `Overrun` says
so, and every task made runnable that waits for a time which has come. What
else the shell does is what the event has it do, and the decision is the
scheduler's answer for that new table, with the timer and the sleep that
belong to it. -/
structure Step (tasks : List Task) (channels : List Channel) (signals : List Signal)
    (interrupts : List Interrupt) (sleeps : List SleepState) (event : kernel.Event)
    (last now : Nat) (tasks' : List Task) (run wakeAt sleep : Option Nat)
    (effect : kernel.Effect) : Prop where
  table : ∃ ran charged taken applied, PickNext tasks ran ∧
    Billed tasks ran last now charged ∧ Overrun charged ran event taken ∧
    Applied charged channels signals interrupts (applied, effect) taken ∧
    tasks' = applied.map (wake now)
  timed : Timed tasks' interrupts sleeps now run wakeAt sleep
  run : PickNext tasks' run

/-- No task can run again: none is runnable, none waits for a time, and none
waits for a message that an interrupt of its own can bring. -/
def Over (tasks : List Task) (interrupts : List Interrupt) : Prop :=
  (∀ t ∈ tasks, ¬ Runnable t) ∧ (∀ t ∈ tasks, wakeTime t = none) ∧ ¬ Expected tasks interrupts

/-- What a kernel entry at time `now` must never do: it leaves every faulted
task exactly as it was, unless the event is that the supervisor of the task,
which runs, restarts it; and the task it selects, if any, is runnable.
Together: a faulted task does not run again until its supervisor restarts
it. -/
structure Contained (tasks tasks' : List Task) (event : kernel.Event) (now : Nat)
    (run : Option Nat) : Prop where
  faulted : ∀ (i : Nat) (t : Task),
    tasks[i]? = some t → t.state = .Faulted → tasks'[i]? = some t ∨
      ∃ tid partner, event = .Restart tid partner ∧ partner.val = i ∧
        supervisorOf t = some tid.val ∧ Runs tasks tid.val ∧
        tasks'[i]? = some (wake now (restarted t))
  run : ∀ (i : Nat), run = some i → ∃ t, tasks'[i]? = some t ∧ Runnable t

/-- The form in which the kernel keeps a task state between two entries: a
code for the kind of state, the time until which the task sleeps or waits
for a message, and the task that it waits for. The seven codes differ from
each other in four bits. -/
def stored : TaskState → Stored
  | .Runnable => { kind := 15#u8, time := 0#u64, partner := 0#usize }
  | .Sleeping wakeAt => { kind := 51#u8, time := wakeAt, partner := 0#usize }
  | .Faulted => { kind := 85#u8, time := 0#u64, partner := 0#usize }
  | .Receiving none => { kind := 60#u8, time := 0#u64, partner := 0#usize }
  | .Receiving (some limit) => { kind := 105#u8, time := limit, partner := 0#usize }
  | .Sending partner => { kind := 90#u8, time := 0#u64, partner := partner }
  | .Awaiting partner => { kind := 102#u8, time := 0#u64, partner := partner }

/-- The number of bits in which two codes differ. -/
def distance (a b : U8) : Nat :=
  ((List.range 8).filter fun bit => a.val.testBit bit != b.val.testBit bit).length

/-- Task `i` waits for task `j`, directly or through tasks that wait in
between. -/
inductive WaitsOn (tasks : List Task) : Nat → Nat → Prop
  | direct {i j : Nat} {t : Task} :
    tasks[i]? = some t → waitsFor t = some j → WaitsOn tasks i j
  | through {i j k : Nat} {t : Task} :
    tasks[i]? = some t → waitsFor t = some j → WaitsOn tasks j k → WaitsOn tasks i k

/-- Every task that waits for a task has a channel to it. -/
def WaitsPermitted (tasks : List Task) (channels : List Channel) : Prop :=
  ∀ (i : Nat) (t : Task) (partner : Nat), tasks[i]? = some t →
    waitsFor t = some partner → Permitted channels i partner

/-- No task that waits for a message has a notification that it has not
taken. -/
def Attentive (tasks : List Task) : Prop :=
  ∀ t ∈ tasks, Listens t → t.pending = 0#u32

/-- What every kernel entry at time `last` leaves true of the state: no task
waits for a time before `last`, every task that waits for a task has a
channel to it, no task that waits for a message has a notification that it
has not taken, and `current` is the scheduler's answer for the task table.
A state of which one of these is false is not one that an entry has left.
The converse does not hold: not every state of which all four are true can
be reached. -/
structure Consistent (tasks : List Task) (channels : List Channel) (current : Option Nat)
    (last : Nat) : Prop where
  settled : ∀ t ∈ tasks, ∀ w, wakeTime t = some w → last ≤ w
  permitted : WaitsPermitted tasks channels
  attentive : Attentive tasks
  current : PickNext tasks current

end DeRTOS.Spec
