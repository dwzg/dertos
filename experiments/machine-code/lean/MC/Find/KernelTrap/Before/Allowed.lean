import MC.Find.KernelTrap.Allowed
import MC.Find.Entered
import MC.Find.Meets
import DeRTOS.Proofs.Kernel

/-!
# From 0x80005506 to behind the loop at 0x80005516, against `kernel.allowed`

Written by `tools/enter.py`. The code from 0x80005506 to the loop is straight
and stores nothing; it writes `a0`, `a1`, `a4`. `Before` is what the loop's theorem
assumes at the loop, said of the state at 0x80005506; what that code sets
itself is not in it.
-/

open MC MC.Image.KernelTrap
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.KernelTrap.Allowed

/-- At 0x80005506, before the code that leads to the loop. -/
structure Before (signals : Slice Signal) («from» : Usize) («to» : Usize) (bits : U32) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = 0x80005506#32
  r0 : (s.get 16#5).toNat = «from».val
  r1 : (s.get 12#5).toNat = «to».val
  r2 : s.get 13#5 = bits.bv
  rest : Steps (s.word (s.get 2#5 + 16#32) + 8#32) (((s.get 14#5 <<< 3) + (s.get 14#5 <<< 2)) + (s.word (s.get 2#5 + 16#32) + 8#32)) 12 (signals.val.length - 0)
  more : 0 < signals.val.length
  table : ∀ j (h : 0 + j < signals.val.length),
    Entry s ((s.word (s.get 2#5 + 16#32) + 8#32) + BitVec.ofNat 32 (12 * j)) signals.val[0 + j]

/-- Behind the loop: the result of the model's function in the registers,
and of the state `s0` at 0x80005506 the memory and every register that
neither the code before the loop nor the loop writes. -/
def Behind (s0 : State) (r : Bool) (s : State) : Prop := s.pc = 0x8000553c#32 ∧ Wrote [8#5, 9#5, 10#5, 11#5, 14#5, 15#5] s0 s ∧ (s.get 10#5 = if r then 1#32 else 0#32)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- The code before the loop leads to the loop's first instruction, in
the state that the loop's theorem asks for. -/
theorem reaches (signals : Slice Signal) («from» : Usize) («to» : Usize) (bits : U32) (s : State) (h : Before signals «from» «to» bits s) :
    Leads s fun u => Head u signals «from» «to» bits (false, 0#usize) u ∧ Wrote [10#5, 11#5, 14#5] s u ∧ u.get 14#5 = (((s.get 14#5 <<< 3) + (s.get 14#5 <<< 2)) + (s.word (s.get 2#5 + 16#32) + 8#32)) := by
  have hload := h.loaded
  have hpc := h.pc
  walk_to 0x80005516#32
  subst_vars
  refine Leads.here ?_
  try beta_reduce
  refine ⟨⟨by is_loaded, by tidy, Wrote.none _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · first
    | (tidy; done)
    | rfl
    | decide
    | (tidy; simp; done)
    | (tidy; simp [wide]; done)
    | (refine ⟨?_, ?_⟩ <;> (first | (tidy; done) | (tidy; simp [wide]; done)))
  · first
    | ((first | (tidy; done) | (tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE r0")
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
    | ((first | (tidy; done) | (tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE r1")
    | (tidy; exact h.r1)
    | (have hf := h.r1; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.r1; bv_omega)
        | exact Steps.of_eq h.r1 (by tidy) (by tidy) rfl
    | (intro a b; exact (h.r1 a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.r1 a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.r1 a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.r1 a; bv_omega))
        | exact h.r1
  · first
    | ((first | (tidy; done) | (tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE r2")
    | (tidy; exact h.r2)
    | (have hf := h.r2; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.r2; bv_omega)
        | exact Steps.of_eq h.r2 (by tidy) (by tidy) rfl
    | (intro a b; exact (h.r2 a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.r2 a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.r2 a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.r2 a; bv_omega))
        | exact h.r2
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

/-- From 0x80005506: where the model's function returns a value, the
machine arrives behind the loop with that value. -/
theorem called (signals : Slice Signal) («from» : Usize) («to» : Usize) (bits : U32) (s : State) (h : Before signals «from» «to» bits s) :
    Gen.Returns (kernel.allowed signals «from» «to» bits) fun r => Leads s (Behind s r) := by
  unfold kernel.allowed
  exact returns_after (reaches signals «from» «to» bits s h) fun u ⟨hu, hw, he14⟩ =>
    (loop signals «from» «to» bits false 0#usize u u (Or.inl hu)).imp fun r hr =>
      Leads.then hr fun v ⟨hpc, hw2, hv⟩ => Leads.here ⟨hpc, Wrote.then hw hw2 (by decide) (by decide), hv⟩

/-- What the code before the loop sets and the loop does not write:
behind the loop as the code before it left it, said of the state `s0`
at 0x80005506. -/
def Left (s0 s : State) : Prop := s.get 14#5 = (((s0.get 14#5 <<< 3) + (s0.get 14#5 <<< 2)) + (s0.word (s0.get 2#5 + 16#32) + 8#32))

/-- `called`, and what the registers that the loop keeps hold. -/
theorem leaves (signals : Slice Signal) («from» : Usize) («to» : Usize) (bits : U32) (s : State) (h : Before signals «from» «to» bits s) :
    Gen.Returns (kernel.allowed signals «from» «to» bits) fun r => Leads s fun u => Behind s r u ∧ Left s u := by
  unfold kernel.allowed
  exact returns_after (reaches signals «from» «to» bits s h) fun u ⟨hu, hw, he14⟩ =>
    (loop signals «from» «to» bits false 0#usize u u (Or.inl hu)).imp fun r hr =>
      Leads.then hr fun v ⟨hpc, hw2, hv⟩ => Leads.here ⟨⟨hpc, Wrote.then hw hw2 (by decide) (by decide), hv⟩, (hw2.get (by decide)).trans he14⟩

section
open DeRTOS.Spec DeRTOS.Proofs

/-- With what is proven of the source: from 0x80005506 the model's
function returns a value, the specification of the core holds of it
(`allowed_spec`), and the machine arrives behind the loop with it. -/
theorem computes (signals : Slice Signal) («from» : Usize) («to» : Usize) (bits : U32) (s : State) (h : Before signals «from» «to» bits s) :
    kernel.allowed signals «from» «to» bits ⦃ r =>
      (r = true ↔ Allowed signals.val «from».val «to».val bits) ∧ Leads s (Behind s r) ⦄ :=
  meets (DeRTOS.Proofs.allowed_spec signals «from» «to» bits) (called signals «from» «to» bits s h)

end

#print axioms computes
#print axioms leaves

end MC.Find.KernelTrap.Allowed
