import MC.Find.KernelTrap.Most_urgent3
import MC.Find.Entered
import MC.Find.Meets
import DeRTOS.Proofs.Kernel

/-!
# From 0x80005692 to behind the loop at 0x8000569c, against `sched.most_urgent`

Written by `tools/enter.py`. The code from 0x80005692 to the loop is straight
and stores nothing; it writes `t0`, `s1`, `a4`, `a5`. `Before` is what the loop's theorem
assumes at the loop, said of the state at 0x80005692; what that code sets
itself is not in it.
-/

open MC MC.Image.KernelTrap
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.KernelTrap.Most_urgent3

/-- At 0x80005692, before the code that leads to the loop. -/
structure Before (tasks : Slice Task) (receiver : Option Usize) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = 0x80005692#32
  r0 : ∃ x, receiver = some x ∧ (s.get 13#5).toNat = x.val
  count : tasks.val.length = 2
  more : 0 < tasks.val.length
  one0 : s.get 10#5 = BitVec.ofNat 32 0
  table : ∀ j (h : 0 + j < tasks.val.length),
    Entry s (if j = 0 then (s.get 2#5 + 376#32) else s.get 21#5) tasks.val[0 + j]
  all0 : ∀ h : 0 < tasks.val.length, Entry s (s.get 2#5 + 376#32) tasks.val[0]
  all1 : ∀ h : 1 < tasks.val.length, Entry s ((s.get 2#5 + 376#32) + 80#32) tasks.val[1]

/-- Behind the loop: the result of the model's function in the registers,
and of the state `s0` at 0x80005692 the memory and every register that
neither the code before the loop nor the loop writes. -/
def Behind (s0 : State) (r : Option Usize) (s : State) : Prop := s.pc = 0x800056de#32 ∧ Wrote [5#5, 7#5, 8#5, 9#5, 10#5, 11#5, 14#5, 15#5] s0 s ∧ (Kept (s.get 9#5) (s.get 7#5) r)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- The code before the loop leads to the loop's first instruction, in
the state that the loop's theorem asks for. -/
theorem reaches (tasks : Slice Task) (receiver : Option Usize) (s : State) (h : Before tasks receiver s) :
    Leads s fun u => Head u tasks receiver (none, 0#usize) u ∧ Wrote [5#5, 9#5, 14#5, 15#5] s u ∧ u.get 5#5 = s.get 2#5 + 376#32 := by
  have hload := h.loaded
  have hpc := h.pc
  walk_to 0x8000569c#32
  subst_vars
  refine Leads.here ?_
  try beta_reduce
  refine ⟨⟨by is_loaded, by tidy, Wrote.none _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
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
    | ((first | (tidy; done) | (simp only [Kept]; tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE count")
    | (tidy; exact h.count)
    | (have hf := h.count; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.count; bv_omega)
        | exact Steps.of_eq h.count (by tidy) (by tidy) rfl
    | (intro a b; exact (h.count a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.count a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.count a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.count a; bv_omega))
        | exact h.count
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
    | (tidy; done)
    | rfl
    | decide
    | (tidy; simp; done)
    | (tidy; simp [wide]; done)
    | (refine ⟨?_, ?_⟩ <;> (first | (tidy; done) | (tidy; simp [wide]; done)))
  · first
    | ((first | (tidy; done) | (simp only [Kept]; tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE one0")
    | (tidy; exact h.one0)
    | (have hf := h.one0; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.one0; bv_omega)
        | exact Steps.of_eq h.one0 (by tidy) (by tidy) rfl
    | (intro a b; exact (h.one0 a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.one0 a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.one0 a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.one0 a; bv_omega))
        | exact h.one0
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
    | ((first | (tidy; done) | (simp only [Kept]; tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE all0")
    | (tidy; exact h.all0)
    | (have hf := h.all0; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.all0; bv_omega)
        | exact Steps.of_eq h.all0 (by tidy) (by tidy) rfl
    | (intro a b; exact (h.all0 a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.all0 a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.all0 a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.all0 a; bv_omega))
        | exact h.all0
  · first
    | ((first | (tidy; done) | (simp only [Kept]; tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE all1")
    | (tidy; exact h.all1)
    | (have hf := h.all1; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.all1; bv_omega)
        | exact Steps.of_eq h.all1 (by tidy) (by tidy) rfl
    | (intro a b; exact (h.all1 a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.all1 a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.all1 a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.all1 a; bv_omega))
        | exact h.all1
  · (repeat (with_reducible first | refine Wrote.jump ?_ _ | refine Wrote.set ?_ (by decide) _)); exact Wrote.none _ _
  · tidy

/-- From 0x80005692: where the model's function returns a value, the
machine arrives behind the loop with that value. -/
theorem called (tasks : Slice Task) (receiver : Option Usize) (s : State) (h : Before tasks receiver s) :
    Gen.Returns (sched.most_urgent tasks receiver) fun r => Leads s (Behind s r) := by
  unfold sched.most_urgent
  exact returns_after (reaches tasks receiver s h) fun u ⟨hu, hw, he5⟩ =>
    (loop tasks receiver none 0#usize u u (Or.inl hu)).imp fun r hr =>
      Leads.then hr fun v ⟨hpc, hw2, hv⟩ => Leads.here ⟨hpc, Wrote.then hw hw2 (by decide) (by decide), hv⟩

/-- What the code before the loop sets and the loop does not write:
behind the loop as the code before it left it, said of the state `s0`
at 0x80005692. -/
def Left (s0 s : State) : Prop := s.get 5#5 = s0.get 2#5 + 376#32

/-- `called`, and what the registers that the loop keeps hold. -/
theorem leaves (tasks : Slice Task) (receiver : Option Usize) (s : State) (h : Before tasks receiver s) :
    Gen.Returns (sched.most_urgent tasks receiver) fun r => Leads s fun u => Behind s r u ∧ Left s u := by
  unfold sched.most_urgent
  exact returns_after (reaches tasks receiver s h) fun u ⟨hu, hw, he5⟩ =>
    (loop tasks receiver none 0#usize u u (Or.inl hu)).imp fun r hr =>
      Leads.then hr fun v ⟨hpc, hw2, hv⟩ => Leads.here ⟨⟨hpc, Wrote.then hw hw2 (by decide) (by decide), hv⟩, (hw2.get (by decide)).trans he5⟩

section
open DeRTOS.Spec DeRTOS.Proofs

/-- With what is proven of the source: from 0x80005692 the model's
function returns a value, the specification of the core holds of it
(`most_urgent_spec`), and the machine arrives behind the loop with it. -/
theorem computes (tasks : Slice Task) (receiver : Option Usize) (s : State) (h : Before tasks receiver s) :
    sched.most_urgent tasks receiver ⦃ r =>
      (MostUrgent (Wanted receiver) tasks.val (answer r)) ∧ Leads s (Behind s r) ⦄ :=
  meets (DeRTOS.Proofs.most_urgent_spec tasks receiver) (called tasks receiver s h)

end

#print axioms computes
#print axioms leaves

end MC.Find.KernelTrap.Most_urgent3
