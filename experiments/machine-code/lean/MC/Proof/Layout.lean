import MC.Rv32
import DeRTOS.Proofs.Kernel

/-!
# How the data of the proven core lies in memory

The proofs about functions of the core in a kernel image say what the
bytes do to a table of tasks in memory. For that they have to say how a
task, and an effect that a function returns, lie in memory. The compiler
chose all of it for the build; none of it is taken on trust: these
definitions tie memory to the values of the model that Aeneas made of the
source, and with a wrong offset or number the proofs fail. They say only
what the functions proven so far read or write.

A number of the model is as wide as the machine that the model is for,
which the model leaves open. Here it is the number that a word of 32 bits
holds, and that is said of every number that lies in memory.
-/

open MC DeRTOS.Spec
open Aeneas Aeneas.Std dertos_core dertos_core.task dertos_core.config

namespace MC.Layout

/-- The number that stands for a state. A state that carries an optional
time has the numbers 0 and 1, of that option, and the others follow from 2
on in the order of the source, with a gap where that state would be. -/
def tag : TaskState → Word
  | .Receiving none => 0#32
  | .Receiving (some _) => 1#32
  | .Runnable => 2#32
  | .Sleeping _ => 3#32
  | .Faulted => 4#32
  | .Sending _ => 6#32
  | .Awaiting _ => 7#32

/-- What a fault of the task means, in three words of the task at `a`: a
number, and for a report the supervisor and the bits. -/
def PolicyAt (s : State) (a : Word) : OnFault → Prop
  | .Stop => s.word (a + 56#32) = 0#32
  | .Halt => s.word (a + 56#32) = 1#32
  | .Report supervisor bits =>
    s.word (a + 56#32) = 2#32 ∧ (s.word (a + 60#32)).toNat = supervisor.val ∧
      s.word (a + 64#32) = bits.bv

/-- What is said of the 80 bytes of a task at `a`: the number of its state
is a word of eight bytes at 24; the task that a sending task has sent to
is the word at 32; what a fault means is in three words from 56; and its
kept notifications are the word at 72. -/
structure TaskAt (s : State) (a : Word) (t : Task) : Prop where
  tag : s.word (a + 24#32) = tag t.state
  high : s.word (a + 28#32) = 0#32
  partner : ∀ p, t.state = .Sending p ∨ t.state = .Awaiting p →
    (s.word (a + 32#32)).toNat = p.val
  policy : PolicyAt s a t.on_fault
  pending : s.word (a + 72#32) = t.pending.bv

/-- A table of tasks at `table`: 80 bytes each, one after the other. -/
def TableAt (s : State) (table : Word) (tasks : List Task) : Prop :=
  ∀ i (h : i < tasks.length), TaskAt s (table + BitVec.ofNat 32 (80 * i)) tasks[i]

/-- An effect in the twelve bytes at `a`, for the three effects that the
functions proven so far have: a number, and for a notification the task
and the bits. -/
def EffectAt (s : State) (a : Word) : kernel.Effect → Prop
  | .Nothing => s.word a = 0#32
  | .Notification receiver bits =>
    s.word a = 2#32 ∧ (s.word (a + 4#32)).toNat = receiver.val ∧ s.word (a + 8#32) = bits.bv
  | .Halt => s.word a = 5#32
  | _ => False

/-! ## What stays as it lay -/

theorem PolicyAt.of_words {s u : State} {a : Word} {p : OnFault} (h : PolicyAt s a p)
    (h0 : u.word (a + 56#32) = s.word (a + 56#32)) (h4 : u.word (a + 60#32) = s.word (a + 60#32))
    (h8 : u.word (a + 64#32) = s.word (a + 64#32)) : PolicyAt u a p := by
  cases p <;> simp_all [PolicyAt]

/-- A task whose state has changed, and no word of it from 32 on. -/
theorem TaskAt.state {s u : State} {a : Word} {t : Task} (st : TaskState) (h : TaskAt s a t)
    (h24 : u.word (a + 24#32) = Layout.tag st) (h28 : u.word (a + 28#32) = 0#32)
    (hst : ∀ p, st = .Sending p ∨ st = .Awaiting p → t.state = .Sending p ∨ t.state = .Awaiting p)
    (hw : ∀ d : Word, 32 ≤ d.toNat → d.toNat + 4 ≤ 80 → u.word (a + d) = s.word (a + d)) :
    TaskAt u a (setState st t) :=
  ⟨h24, h28, fun p hp => by rw [hw 32#32 (by decide) (by decide)]; exact h.partner p (hst p hp),
   h.policy.of_words (hw 56#32 (by decide) (by decide)) (hw 60#32 (by decide) (by decide))
     (hw 64#32 (by decide) (by decide)),
   (hw 72#32 (by decide) (by decide)).trans h.pending⟩

/-- A task whose kept notifications have changed, and no word before
them. -/
theorem TaskAt.notified {s u : State} {a : Word} {t : Task} (bits : U32) (h : TaskAt s a t)
    (h72 : u.word (a + 72#32) = (t.pending ||| bits).bv)
    (hw : ∀ d : Word, d.toNat + 4 ≤ 72 → u.word (a + d) = s.word (a + d)) :
    TaskAt u a (notified bits t) :=
  ⟨(hw 24#32 (by decide)).trans h.tag, (hw 28#32 (by decide)).trans h.high,
   fun p hp => by rw [hw 32#32 (by decide)]; exact h.partner p hp,
   h.policy.of_words (hw 56#32 (by decide)) (hw 60#32 (by decide)) (hw 64#32 (by decide)), h72⟩

/-- A task whose words are as they were lies as it lay. -/
theorem TaskAt.of_words {s u : State} {a : Word} {t : Task} (h : TaskAt s a t)
    (hw : ∀ d : Word, d.toNat + 4 ≤ 80 → u.word (a + d) = s.word (a + d)) : TaskAt u a t :=
  h.state t.state ((hw 24#32 (by decide)).trans h.tag) ((hw 28#32 (by decide)).trans h.high)
    (fun _ hp => hp) fun d _ hd => hw d hd

/-- Two places at a distance that arithmetic knows lie apart. -/
macro "far" : term => `(⟨by bv_omega, by bv_omega⟩)

/-- A word of a task that the changed bytes do not reach is as it was:
the bytes that changed are `n` from `c` on and `m` from `o` on, and the
task lies apart from the second of these areas. -/
theorem word_of_task {t u : State} {a c o d : Word} {n m : Nat}
    (hmem : ∀ x, n ≤ (x - c).toNat → m ≤ (x - o).toNat → u.mem x = t.mem x)
    (hout : Apart a 80 o m) (hd : d.toNat + 4 ≤ 80) (hc : Apart (a + d) 4 c n) :
    u.word (a + d) = t.word (a + d) :=
  State.word_kept hmem hc (hout.part (by bv_omega) (by decide))

/-- A task that lies apart from the two areas in which bytes have changed
is as it was. -/
theorem TaskAt.kept {s u : State} {a b o : Word} {n m : Nat} {t : Task} (h : TaskAt s a t)
    (hmem : ∀ x, n ≤ (x - b).toNat → m ≤ (x - o).toNat → u.mem x = s.mem x)
    (h1 : Apart a 80 b n) (h2 : Apart a 80 o m) : TaskAt u a t :=
  h.of_words fun _ hd =>
    State.word_kept hmem (h1.part (by bv_omega) (by decide)) (h2.part (by bv_omega) (by decide))

/-- A table in the same memory lies as it lay. -/
theorem TableAt.of_mem {s u : State} {table : Word} {tasks : List Task} (h : TableAt s table tasks)
    (hm : u.mem = s.mem) : TableAt u table tasks := fun i hi =>
  (h i hi).of_words fun d _ => by simp only [State.word, hm]

theorem TableAt.pair {s : State} {table : Word} {t0 t1 : Task} (h0 : TaskAt s table t0)
    (h1 : TaskAt s (table + 80#32) t1) : TableAt s table [t0, t1] := by
  intro i hi
  match i, hi with
  | 0, _ => simpa using h0
  | 1, _ => simpa using h1

/-- A table of two tasks that lies apart from the bytes that have changed
is as it was. -/
theorem TableAt.kept {s u : State} {table b : Word} {n : Nat} {tasks : List Task}
    (h : TableAt s table tasks) (hlen : tasks.length = 2)
    (hmem : ∀ x, n ≤ (x - b).toNat → u.mem x = s.mem x) (hb : Apart table 160 b n) :
    TableAt u table tasks := by
  intro i hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals
    exact (h _ hi).kept (fun x h1 _ => hmem x h1) (hb.part (by bv_omega) (by decide))
      (hb.part (by bv_omega) (by decide))

end MC.Layout
