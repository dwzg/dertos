import MC.Find.SelftestConsistent.Attentive
import MC.Find.Entered
import MC.Find.Meets
import DeRTOS.Proofs.Kernel

/-!
# From 0x80008128 to behind the loop at 0x80008130, against `kernel.attentive`

Written by `tools/enter.py`. The code from 0x80008128 to the loop is straight
and stores nothing; it writes `t0`, `a2`, `a3`. `Before` is what the loop's theorem
assumes at the loop, said of the state at 0x80008128; what that code sets
itself is not in it.
-/

open MC MC.Image.SelftestConsistent
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.SelftestConsistent.Attentive

/-- At 0x80008128, before the code that leads to the loop. -/
structure Before (tasks : Slice Task) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = 0x80008128#32
  rest : Steps (s.get 10#5 + 72#32) (s.get 5#5 + (s.get 10#5 + 72#32)) 80 (tasks.val.length - 0)
  more : 0 < tasks.val.length
  table : ∀ j (h : 0 + j < tasks.val.length),
    Entry s ((s.get 10#5 + 72#32) + BitVec.ofNat 32 (80 * j)) tasks.val[0 + j]

/-- Behind the loop: the result of the model's function in the registers,
and of the state `s0` at 0x80008128 the memory and every register that
neither the code before the loop nor the loop writes. -/
def Behind (s0 : State) (r : Bool) (s : State) : Prop := s.pc = 0x80008160#32 ∧ Wrote [5#5, 8#5, 9#5, 12#5, 13#5, 14#5, 15#5] s0 s ∧ (s.get 13#5 = if r then 1#32 else 0#32)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- The code before the loop leads to the loop's first instruction, in
the state that the loop's theorem asks for. -/
theorem reaches (tasks : Slice Task) (s : State) (h : Before tasks s) :
    Leads s fun u => Head u tasks (true, 0#usize) u ∧ Wrote [5#5, 12#5, 13#5] s u ∧ u.get 5#5 = (s.get 5#5 + (s.get 10#5 + 72#32)) := by
  have hload := h.loaded
  have hpc := h.pc
  walk_to 0x80008130#32
  subst_vars
  refine Leads.here ?_
  try beta_reduce
  refine ⟨⟨by is_loaded, by tidy, Wrote.none _ _, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · first
    | (tidy; done)
    | rfl
    | decide
    | (tidy; simp; done)
    | (tidy; simp [wide]; done)
    | (refine ⟨?_, ?_⟩ <;> (first | (tidy; done) | (tidy; simp [wide]; done)))
  · first
    | ((first | (tidy; done) | (tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE rest")
    | (tidy; exact h.rest)
    | (have hf := h.rest; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.rest; bv_omega)
        | exact Steps.of_eq h.rest (by tidy) (by tidy) rfl
    | (intro a b; exact (h.rest a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.rest a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.rest a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.rest a; bv_omega))
        | exact h.rest
  · first
    | ((first | (tidy; done) | (tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE more")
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
    | ((first | (tidy; done) | (tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE table")
    | (tidy; exact h.table)
    | (have hf := h.table; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.table; bv_omega)
        | exact Steps.of_eq h.table (by tidy) (by tidy) rfl
    | (intro a b; exact (h.table a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.table a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.table a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.table a; bv_omega))
        | exact h.table
  · (repeat (with_reducible first | refine Wrote.jump ?_ _ | refine Wrote.set ?_ (by decide) _)); exact Wrote.none _ _
  · tidy

/-- From 0x80008128: where the model's function returns a value, the
machine arrives behind the loop with that value. -/
theorem called (tasks : Slice Task) (s : State) (h : Before tasks s) :
    Gen.Returns (kernel.attentive tasks) fun r => Leads s (Behind s r) := by
  unfold kernel.attentive
  exact returns_after (reaches tasks s h) fun u ⟨hu, hw, he5⟩ =>
    (loop tasks true 0#usize u u (Or.inl hu)).imp fun r hr =>
      Leads.then hr fun v ⟨hpc, hw2, hv⟩ => Leads.here ⟨hpc, Wrote.then hw hw2 (by decide) (by decide), hv⟩

/-- What the code before the loop sets and the loop does not write:
behind the loop as the code before it left it, said of the state `s0`
at 0x80008128. -/
def Left (s0 s : State) : Prop := s.get 5#5 = (s0.get 5#5 + (s0.get 10#5 + 72#32))

/-- `called`, and what the registers that the loop keeps hold. -/
theorem leaves (tasks : Slice Task) (s : State) (h : Before tasks s) :
    Gen.Returns (kernel.attentive tasks) fun r => Leads s fun u => Behind s r u ∧ Left s u := by
  unfold kernel.attentive
  exact returns_after (reaches tasks s h) fun u ⟨hu, hw, he5⟩ =>
    (loop tasks true 0#usize u u (Or.inl hu)).imp fun r hr =>
      Leads.then hr fun v ⟨hpc, hw2, hv⟩ => Leads.here ⟨⟨hpc, Wrote.then hw hw2 (by decide) (by decide), hv⟩, (hw2.get (by decide)).trans he5⟩

section
open DeRTOS.Spec DeRTOS.Proofs

/-- With what is proven of the source: from 0x80008128 the model's
function returns a value, the specification of the core holds of it
(`attentive_spec`), and the machine arrives behind the loop with it. -/
theorem computes (tasks : Slice Task) (s : State) (h : Before tasks s) :
    kernel.attentive tasks ⦃ r =>
      (r = true ↔ Attentive tasks.val) ∧ Leads s (Behind s r) ⦄ :=
  meets (DeRTOS.Proofs.attentive_spec tasks) (called tasks s h)

end

#print axioms computes
#print axioms leaves

end MC.Find.SelftestConsistent.Attentive
