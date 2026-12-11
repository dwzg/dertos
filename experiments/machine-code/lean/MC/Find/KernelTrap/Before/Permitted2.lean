import MC.Find.KernelTrap.Permitted2
import MC.Find.Entered
import MC.Find.Meets
import DeRTOS.Proofs.Kernel

/-!
# From 0x8000557c to behind the loop at 0x80005586, against `kernel.permitted`

Written by `tools/enter.py`. The code from 0x8000557c to the loop is straight
and stores nothing; it writes `a1`, `a3`, `a4`. `Before` is what the loop's theorem
assumes at the loop, said of the state at 0x8000557c; what that code sets
itself is not in it.
-/

open MC MC.Image.KernelTrap
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.KernelTrap.Permitted2

/-- At 0x8000557c, before the code that leads to the loop. -/
structure Before (channels : Slice Channel) («from» : Usize) («to» : Usize) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = 0x8000557c#32
  r0 : (s.get 16#5).toNat = «from».val
  r1 : (s.get 12#5).toNat = «to».val
  rest : Steps (s.word (s.get 2#5 + 72#32) + 4#32) ((s.word (s.get 2#5 + 12#32)) + (s.word (s.get 2#5 + 72#32) + 4#32)) 8 (channels.val.length - 0)
  more : 0 < channels.val.length
  table : ∀ j (h : 0 + j < channels.val.length),
    Entry s ((s.word (s.get 2#5 + 72#32) + 4#32) + BitVec.ofNat 32 (8 * j)) channels.val[0 + j]

/-- Behind the loop: the result of the model's function in the registers,
and of the state `s0` at 0x8000557c the memory and every register that
neither the code before the loop nor the loop writes. -/
def Behind (s0 : State) (r : Bool) (s : State) : Prop := s.pc = 0x800055a0#32 ∧ Wrote [9#5, 11#5, 13#5, 14#5, 15#5] s0 s ∧ (s.get 11#5 = if r then 1#32 else 0#32)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- The code before the loop leads to the loop's first instruction, in
the state that the loop's theorem asks for. -/
theorem reaches (channels : Slice Channel) («from» : Usize) («to» : Usize) (s : State) (h : Before channels «from» «to» s) :
    Leads s fun u => Head u channels «from» «to» (false, 0#usize) u ∧ Wrote [11#5, 13#5, 14#5] s u ∧ u.get 14#5 = ((s.word (s.get 2#5 + 12#32)) + (s.word (s.get 2#5 + 72#32) + 4#32)) := by
  have hload := h.loaded
  have hpc := h.pc
  walk_to 0x80005586#32
  subst_vars
  refine Leads.here ?_
  try beta_reduce
  refine ⟨⟨by is_loaded, by tidy, Wrote.none _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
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

/-- From 0x8000557c: where the model's function returns a value, the
machine arrives behind the loop with that value. -/
theorem called (channels : Slice Channel) («from» : Usize) («to» : Usize) (s : State) (h : Before channels «from» «to» s) :
    Gen.Returns (kernel.permitted channels «from» «to») fun r => Leads s (Behind s r) := by
  unfold kernel.permitted
  exact returns_after (reaches channels «from» «to» s h) fun u ⟨hu, hw, he14⟩ =>
    (loop channels «from» «to» false 0#usize u u (Or.inl hu)).imp fun r hr =>
      Leads.then hr fun v ⟨hpc, hw2, hv⟩ => Leads.here ⟨hpc, Wrote.then hw hw2 (by decide) (by decide), hv⟩

/-- What the code before the loop sets and the loop does not write:
behind the loop as the code before it left it, said of the state `s0`
at 0x8000557c. -/
def Left (s0 s : State) : Prop := s.get 14#5 = ((s0.word (s0.get 2#5 + 12#32)) + (s0.word (s0.get 2#5 + 72#32) + 4#32))

/-- `called`, and what the registers that the loop keeps hold. -/
theorem leaves (channels : Slice Channel) («from» : Usize) («to» : Usize) (s : State) (h : Before channels «from» «to» s) :
    Gen.Returns (kernel.permitted channels «from» «to») fun r => Leads s fun u => Behind s r u ∧ Left s u := by
  unfold kernel.permitted
  exact returns_after (reaches channels «from» «to» s h) fun u ⟨hu, hw, he14⟩ =>
    (loop channels «from» «to» false 0#usize u u (Or.inl hu)).imp fun r hr =>
      Leads.then hr fun v ⟨hpc, hw2, hv⟩ => Leads.here ⟨⟨hpc, Wrote.then hw hw2 (by decide) (by decide), hv⟩, (hw2.get (by decide)).trans he14⟩

section
open DeRTOS.Spec DeRTOS.Proofs

/-- With what is proven of the source: from 0x8000557c the model's
function returns a value, the specification of the core holds of it
(`permitted_spec`), and the machine arrives behind the loop with it. -/
theorem computes (channels : Slice Channel) («from» : Usize) («to» : Usize) (s : State) (h : Before channels «from» «to» s) :
    kernel.permitted channels «from» «to» ⦃ r =>
      (r = true ↔ Permitted channels.val «from».val «to».val) ∧ Leads s (Behind s r) ⦄ :=
  meets (DeRTOS.Proofs.permitted_spec channels «from» «to») (called channels «from» «to» s h)

end

#print axioms computes
#print axioms leaves

end MC.Find.KernelTrap.Permitted2
