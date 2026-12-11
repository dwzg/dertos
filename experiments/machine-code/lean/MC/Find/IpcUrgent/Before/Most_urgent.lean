import MC.Find.IpcUrgent.Most_urgent
import MC.Find.Entered
import MC.Find.Meets
import DeRTOS.Proofs.Kernel

/-!
# From 0x800064fe to behind the loop at 0x8000650c, against `sched.most_urgent`

Written by `tools/enter.py`. The code from 0x800064fe to the loop is straight
and stores nothing; it writes `t0`, `t1`, `a4`, `a5`, `a6`, `a7`. `Before` is what the loop's theorem
assumes at the loop, said of the state at 0x800064fe; what that code sets
itself is not in it.
-/

open MC MC.Image.IpcUrgent
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.IpcUrgent.Most_urgent

/-- At 0x800064fe, before the code that leads to the loop. -/
structure Before (tasks : Slice Task) (receiver : Option Usize) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = 0x800064fe#32
  r0 : Given (s.get 11#5) (s.get 12#5) receiver
  len : (5#32).toNat = tasks.val.length
  more : 0 < tasks.val.length
  table : ∀ j (h : 0 + j < tasks.val.length),
    Entry s ((s.get 10#5 + 76#32) + BitVec.ofNat 32 (80 * j)) tasks.val[0 + j]
  rows : tasks.val.length = 5
  row0 : ∀ h : 0 < tasks.val.length, Row s (s.get 10#5) tasks.val[0]
  row1 : ∀ h : 1 < tasks.val.length, Row s (s.get 10#5 + 80#32) tasks.val[1]
  row2 : ∀ h : 2 < tasks.val.length, Row s (s.get 10#5 + 160#32) tasks.val[2]
  row3 : ∀ h : 3 < tasks.val.length, Row s (s.get 10#5 + 240#32) tasks.val[3]
  row4 : ∀ h : 4 < tasks.val.length, Row s (s.get 10#5 + 320#32) tasks.val[4]

/-- Behind the loop: the result of the model's function in the registers,
and of the state `s0` at 0x800064fe the memory and every register that
neither the code before the loop nor the loop writes. -/
def Behind (s0 : State) (r : Option Usize) (s : State) : Prop := s.pc = 0x8000656e#32 ∧ Wrote [5#5, 6#5, 7#5, 13#5, 14#5, 15#5, 16#5, 17#5, 28#5] s0 s ∧ (Kept (s.get 16#5) (s.get 7#5) r)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- The code before the loop leads to the loop's first instruction, in
the state that the loop's theorem asks for. -/
theorem reaches (tasks : Slice Task) (receiver : Option Usize) (s : State) (h : Before tasks receiver s) :
    Leads s fun u => Head u tasks receiver (none, 0#usize) u ∧ Wrote [5#5, 6#5, 14#5, 15#5, 16#5, 17#5] s u ∧ u.get 5#5 = 4#32 ∧ u.get 6#5 = 5#32 ∧ u.get 17#5 = 1#32 := by
  have hload := h.loaded
  have hpc := h.pc
  walk_to 0x8000650c#32
  subst_vars
  refine Leads.here ?_
  try beta_reduce
  refine ⟨⟨by is_loaded, by tidy, Wrote.none _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · first | (tidy; done) | (simp only [Kept]; tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))
  · first
    | ((first | (tidy; done) | (simp only [Kept]; tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE r0")
    | (tidy; exact h.r0)
    | (have hf := h.r0; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.r0; bv_omega)
        | exact Steps.of_eq h.r0 (by tidy) (by tidy) rfl
    | (intro a b; exact (h.r0 a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.r0 a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.r0 a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.r0 a; bv_omega))
        | exact h.r0
  · first
    | (tidy; done)
    | rfl
    | decide
    | (tidy; simp; done)
    | (tidy; simp [wide]; done)
    | (refine ⟨?_, ?_⟩ <;> (first | (tidy; done) | (tidy; simp [wide]; done)))
  · first
    | (tidy; done)
    | rfl
    | decide
    | (tidy; simp; done)
    | (tidy; simp [wide]; done)
    | (refine ⟨?_, ?_⟩ <;> (first | (tidy; done) | (tidy; simp [wide]; done)))
  · first
    | (tidy; done)
    | rfl
    | decide
    | (tidy; simp; done)
    | (tidy; simp [wide]; done)
    | (refine ⟨?_, ?_⟩ <;> (first | (tidy; done) | (tidy; simp [wide]; done)))
  · first
    | ((first | (tidy; done) | (simp only [Kept]; tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE len")
    | (tidy; exact h.len)
    | (have hf := h.len; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.len; bv_omega)
        | exact Steps.of_eq h.len (by tidy) (by tidy) rfl
    | (intro a b; exact (h.len a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.len a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.len a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.len a; bv_omega))
        | exact h.len
  · first
    | ((first | (tidy; done) | (simp only [Kept]; tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE more")
    | (tidy; exact h.more)
    | (have hf := h.more; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.more; bv_omega)
        | exact Steps.of_eq h.more (by tidy) (by tidy) rfl
    | (intro a b; exact (h.more a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.more a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.more a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.more a; bv_omega))
        | exact h.more
  · first
    | ((first | (tidy; done) | (simp only [Kept]; tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE table")
    | (tidy; exact h.table)
    | (have hf := h.table; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.table; bv_omega)
        | exact Steps.of_eq h.table (by tidy) (by tidy) rfl
    | (intro a b; exact (h.table a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.table a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.table a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.table a; bv_omega))
        | exact h.table
  · first
    | ((first | (tidy; done) | (simp only [Kept]; tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE rows")
    | (tidy; exact h.rows)
    | (have hf := h.rows; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.rows; bv_omega)
        | exact Steps.of_eq h.rows (by tidy) (by tidy) rfl
    | (intro a b; exact (h.rows a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.rows a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.rows a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.rows a; bv_omega))
        | exact h.rows
  · first
    | ((first | (tidy; done) | (simp only [Kept]; tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE row0")
    | (tidy; exact h.row0)
    | (have hf := h.row0; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.row0; bv_omega)
        | exact Steps.of_eq h.row0 (by tidy) (by tidy) rfl
    | (intro a b; exact (h.row0 a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.row0 a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.row0 a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.row0 a; bv_omega))
        | exact h.row0
  · first
    | ((first | (tidy; done) | (simp only [Kept]; tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE row1")
    | (tidy; exact h.row1)
    | (have hf := h.row1; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.row1; bv_omega)
        | exact Steps.of_eq h.row1 (by tidy) (by tidy) rfl
    | (intro a b; exact (h.row1 a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.row1 a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.row1 a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.row1 a; bv_omega))
        | exact h.row1
  · first
    | ((first | (tidy; done) | (simp only [Kept]; tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE row2")
    | (tidy; exact h.row2)
    | (have hf := h.row2; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.row2; bv_omega)
        | exact Steps.of_eq h.row2 (by tidy) (by tidy) rfl
    | (intro a b; exact (h.row2 a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.row2 a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.row2 a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.row2 a; bv_omega))
        | exact h.row2
  · first
    | ((first | (tidy; done) | (simp only [Kept]; tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE row3")
    | (tidy; exact h.row3)
    | (have hf := h.row3; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.row3; bv_omega)
        | exact Steps.of_eq h.row3 (by tidy) (by tidy) rfl
    | (intro a b; exact (h.row3 a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.row3 a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.row3 a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.row3 a; bv_omega))
        | exact h.row3
  · first
    | ((first | (tidy; done) | (simp only [Kept]; tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE row4")
    | (tidy; exact h.row4)
    | (have hf := h.row4; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.row4; bv_omega)
        | exact Steps.of_eq h.row4 (by tidy) (by tidy) rfl
    | (intro a b; exact (h.row4 a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.row4 a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.row4 a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.row4 a; bv_omega))
        | exact h.row4
  · (repeat (with_reducible first | refine Wrote.jump ?_ _ | refine Wrote.set ?_ (by decide) _)); exact Wrote.none _ _
  · tidy
  · tidy
  · tidy

/-- From 0x800064fe: where the model's function returns a value, the
machine arrives behind the loop with that value. -/
theorem called (tasks : Slice Task) (receiver : Option Usize) (s : State) (h : Before tasks receiver s) :
    Gen.Returns (sched.most_urgent tasks receiver) fun r => Leads s (Behind s r) := by
  unfold sched.most_urgent
  exact returns_after (reaches tasks receiver s h) fun u ⟨hu, hw, he5, he6, he17⟩ =>
    (loop tasks receiver none 0#usize u u (Or.inl hu)).imp fun r hr =>
      Leads.then hr fun v ⟨hpc, hw2, hv⟩ => Leads.here ⟨hpc, Wrote.then hw hw2 (by decide) (by decide), hv⟩

/-- What the code before the loop sets and the loop does not write:
behind the loop as the code before it left it, said of the state `s0`
at 0x800064fe. -/
def Left (s0 s : State) : Prop := s.get 5#5 = 4#32 ∧ s.get 6#5 = 5#32 ∧ s.get 17#5 = 1#32

/-- `called`, and what the registers that the loop keeps hold. -/
theorem leaves (tasks : Slice Task) (receiver : Option Usize) (s : State) (h : Before tasks receiver s) :
    Gen.Returns (sched.most_urgent tasks receiver) fun r => Leads s fun u => Behind s r u ∧ Left s u := by
  unfold sched.most_urgent
  exact returns_after (reaches tasks receiver s h) fun u ⟨hu, hw, he5, he6, he17⟩ =>
    (loop tasks receiver none 0#usize u u (Or.inl hu)).imp fun r hr =>
      Leads.then hr fun v ⟨hpc, hw2, hv⟩ => Leads.here ⟨⟨hpc, Wrote.then hw hw2 (by decide) (by decide), hv⟩, (hw2.get (by decide)).trans he5, (hw2.get (by decide)).trans he6, (hw2.get (by decide)).trans he17⟩

section
open DeRTOS.Spec DeRTOS.Proofs

/-- With what is proven of the source: from 0x800064fe the model's
function returns a value, the specification of the core holds of it
(`most_urgent_spec`), and the machine arrives behind the loop with it. -/
theorem computes (tasks : Slice Task) (receiver : Option Usize) (s : State) (h : Before tasks receiver s) :
    sched.most_urgent tasks receiver ⦃ r =>
      (MostUrgent (Wanted receiver) tasks.val (answer r)) ∧ Leads s (Behind s r) ⦄ :=
  meets (DeRTOS.Proofs.most_urgent_spec tasks receiver) (called tasks receiver s h)

end

#print axioms computes
#print axioms leaves

end MC.Find.IpcUrgent.Most_urgent
