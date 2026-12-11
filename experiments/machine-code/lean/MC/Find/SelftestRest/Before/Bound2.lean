import MC.Find.SelftestRest.Bound2
import MC.Find.Entered
import MC.Find.Meets
import DeRTOS.Proofs.Kernel

/-!
# From 0x80007a4e to behind the loop at 0x80007a60, against `idle.bound`

Written by `tools/enter.py`. The code from 0x80007a4e to the loop is straight
and stores nothing; it writes `t2`, `s1`, `a1`, `a2`, `a3`. `Before` is what the loop's theorem
assumes at the loop, said of the state at 0x80007a4e; what that code sets
itself is not in it.
-/

open MC MC.Image.SelftestRest
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.SelftestRest.Bound2

/-- At 0x80007a4e, before the code that leads to the loop. -/
structure Before (tasks : Slice Task) (least : Usize) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = 0x80007a4e#32
  value : (s.get 16#5).toNat = least.val
  rest : Steps (s.get 11#5 + 68#32) ((s.get 11#5 + 68#32) + ((s.get 12#5 <<< 6) + (s.get 12#5 <<< 4))) 80 (tasks.val.length - 0)
  more : 0 < tasks.val.length
  table : ∀ j (h : 0 + j < tasks.val.length),
    Entry s ((s.get 11#5 + 68#32) + BitVec.ofNat 32 (80 * j)) tasks.val[0 + j]

/-- Behind the loop: the result of the model's function in the registers,
and of the state `s0` at 0x80007a4e the memory and every register that
neither the code before the loop nor the loop writes. -/
def Behind (s0 : State) (r : Usize) (s : State) : Prop := s.pc = 0x80007a8e#32 ∧ Wrote [7#5, 8#5, 9#5, 11#5, 12#5, 13#5, 14#5] s0 s ∧ ((s.get 9#5).toNat = r.val)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- The code before the loop leads to the loop's first instruction, in
the state that the loop's theorem asks for. -/
theorem reaches (tasks : Slice Task) (least : Usize) (s : State) (h : Before tasks least s) :
    Leads s fun u => Head u tasks (least, 0#usize) u ∧ Wrote [7#5, 9#5, 11#5, 12#5, 13#5] s u ∧ u.get 7#5 = ((s.get 11#5 + 68#32) + ((s.get 12#5 <<< 6) + (s.get 12#5 <<< 4))) := by
  have hload := h.loaded
  have hpc := h.pc
  walk_to 0x80007a60#32
  subst_vars
  refine Leads.here ?_
  try beta_reduce
  refine ⟨⟨by is_loaded, by tidy, Wrote.none _ _, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · first
    | ((first | (tidy; done) | (tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE value")
    | (tidy; exact h.value)
    | (have hf := h.value; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.value; bv_omega)
        | exact Steps.of_eq h.value (by tidy) (by tidy) rfl
    | (intro a b; exact (h.value a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.value a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.value a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.value a; bv_omega))
        | exact h.value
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

/-- From 0x80007a4e: where the model's function returns a value, the
machine arrives behind the loop with that value. -/
theorem called (tasks : Slice Task) (least : Usize) (s : State) (h : Before tasks least s) :
    Gen.Returns (idle.bound tasks least) fun r => Leads s (Behind s r) := by
  unfold idle.bound
  exact returns_after (reaches tasks least s h) fun u ⟨hu, hw, he7⟩ =>
    (loop tasks least 0#usize u u (Or.inl hu)).imp fun r hr =>
      Leads.then hr fun v ⟨hpc, hw2, hv⟩ => Leads.here ⟨hpc, Wrote.then hw hw2 (by decide) (by decide), hv⟩

/-- What the code before the loop sets and the loop does not write:
behind the loop as the code before it left it, said of the state `s0`
at 0x80007a4e. -/
def Left (s0 s : State) : Prop := s.get 7#5 = ((s0.get 11#5 + 68#32) + ((s0.get 12#5 <<< 6) + (s0.get 12#5 <<< 4)))

/-- `called`, and what the registers that the loop keeps hold. -/
theorem leaves (tasks : Slice Task) (least : Usize) (s : State) (h : Before tasks least s) :
    Gen.Returns (idle.bound tasks least) fun r => Leads s fun u => Behind s r u ∧ Left s u := by
  unfold idle.bound
  exact returns_after (reaches tasks least s h) fun u ⟨hu, hw, he7⟩ =>
    (loop tasks least 0#usize u u (Or.inl hu)).imp fun r hr =>
      Leads.then hr fun v ⟨hpc, hw2, hv⟩ => Leads.here ⟨⟨hpc, Wrote.then hw hw2 (by decide) (by decide), hv⟩, (hw2.get (by decide)).trans he7⟩

section
open DeRTOS.Spec DeRTOS.Proofs

/-- With what is proven of the source: from 0x80007a4e the model's
function returns a value, the specification of the core holds of it
(`bound_spec`), and the machine arrives behind the loop with it. -/
theorem computes (tasks : Slice Task) (least : Usize) (s : State) (h : Before tasks least s) :
    idle.bound tasks least ⦃ r =>
      (BoundUpTo tasks.val least.val r.val) ∧ Leads s (Behind s r) ⦄ :=
  meets (DeRTOS.Proofs.bound_spec tasks least) (called tasks least s h)

end

#print axioms computes
#print axioms leaves

end MC.Find.SelftestRest.Bound2
