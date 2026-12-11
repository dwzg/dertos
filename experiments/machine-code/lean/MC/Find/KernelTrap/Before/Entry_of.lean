import MC.Find.KernelTrap.Entry_of
import MC.Find.Entered
import MC.Find.Meets
import DeRTOS.Proofs.Kernel

/-!
# From 0x80005388 to behind the loop at 0x8000539c, against `kernel.entry_of`

Written by `tools/enter.py`. The code from 0x80005388 to the loop is straight
and stores nothing; it writes `a0`, `a1`, `a2`, `a3`, `a4`. `Before` is what the loop's theorem
assumes at the loop, said of the state at 0x80005388; what that code sets
itself is not in it.
-/

open MC MC.Image.KernelTrap
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.KernelTrap.Entry_of

/-- At 0x80005388, before the code that leads to the loop. -/
structure Before (interrupts : Slice Interrupt) (line : U32) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = 0x80005388#32
  r0 : s.get 16#5 = line.bv
  rest : Steps (s.word (s.get 2#5 + 28#32) + 4#32) ((s.word (s.get 2#5 + 28#32) + 4#32) + (((s.word (s.get 2#5 + 32#32)) <<< 2) + ((s.word (s.get 2#5 + 32#32)) <<< 3))) 12 (interrupts.val.length - 0)
  more : 0 < interrupts.val.length
  table : ∀ j (h : 0 + j < interrupts.val.length),
    Entry s ((s.word (s.get 2#5 + 28#32) + 4#32) + BitVec.ofNat 32 (12 * j)) interrupts.val[0 + j]

/-- Behind the loop: the result of the model's function in the registers,
and of the state `s0` at 0x80005388 the memory and every register that
neither the code before the loop nor the loop writes. -/
def Behind (s0 : State) (line : U32) (r : Option config.Interrupt) (s : State) : Prop := s.pc = 0x800053be#32 ∧ Wrote [9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5] s0 s ∧ (Kept s line r)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- The code before the loop leads to the loop's first instruction, in
the state that the loop's theorem asks for. -/
theorem reaches (interrupts : Slice Interrupt) (line : U32) (s : State) (h : Before interrupts line s) :
    Leads s fun u => Head u interrupts line (none, 0#usize) u ∧ Wrote [10#5, 11#5, 12#5, 13#5, 14#5] s u ∧ u.get 14#5 = ((s.word (s.get 2#5 + 28#32) + 4#32) + (((s.word (s.get 2#5 + 32#32)) <<< 2) + ((s.word (s.get 2#5 + 32#32)) <<< 3))) := by
  have hload := h.loaded
  have hpc := h.pc
  walk_to 0x8000539c#32
  subst_vars
  refine Leads.here ?_
  try beta_reduce
  refine ⟨⟨by is_loaded, by tidy, Wrote.none _ _, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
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
    | ((first | (tidy; done) | (simp only [Kept]; tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE rest")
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
  · (repeat (with_reducible first | refine Wrote.jump ?_ _ | refine Wrote.set ?_ (by decide) _)); exact Wrote.none _ _
  · tidy

/-- From 0x80005388: where the model's function returns a value, the
machine arrives behind the loop with that value. -/
theorem called (interrupts : Slice Interrupt) (line : U32) (s : State) (h : Before interrupts line s) :
    Gen.Returns (kernel.entry_of interrupts line) fun r => Leads s (Behind s line r) := by
  unfold kernel.entry_of
  exact returns_after (reaches interrupts line s h) fun u ⟨hu, hw, he14⟩ =>
    (loop interrupts line none 0#usize u u (Or.inl hu)).imp fun r hr =>
      Leads.then hr fun v ⟨hpc, hw2, hv⟩ => Leads.here ⟨hpc, Wrote.then hw hw2 (by decide) (by decide), hv⟩

/-- What the code before the loop sets and the loop does not write:
behind the loop as the code before it left it, said of the state `s0`
at 0x80005388. -/
def Left (s0 s : State) : Prop := s.get 14#5 = ((s0.word (s0.get 2#5 + 28#32) + 4#32) + (((s0.word (s0.get 2#5 + 32#32)) <<< 2) + ((s0.word (s0.get 2#5 + 32#32)) <<< 3)))

/-- `called`, and what the registers that the loop keeps hold. -/
theorem leaves (interrupts : Slice Interrupt) (line : U32) (s : State) (h : Before interrupts line s) :
    Gen.Returns (kernel.entry_of interrupts line) fun r => Leads s fun u => Behind s line r u ∧ Left s u := by
  unfold kernel.entry_of
  exact returns_after (reaches interrupts line s h) fun u ⟨hu, hw, he14⟩ =>
    (loop interrupts line none 0#usize u u (Or.inl hu)).imp fun r hr =>
      Leads.then hr fun v ⟨hpc, hw2, hv⟩ => Leads.here ⟨⟨hpc, Wrote.then hw hw2 (by decide) (by decide), hv⟩, (hw2.get (by decide)).trans he14⟩

section
open DeRTOS.Spec DeRTOS.Proofs

/-- With what is proven of the source: from 0x80005388 the model's
function returns a value, the specification of the core holds of it
(`entry_of_spec`), and the machine arrives behind the loop with it. -/
theorem computes (interrupts : Slice Interrupt) (line : U32) (s : State) (h : Before interrupts line s) :
    kernel.entry_of interrupts line ⦃ r =>
      (r = entryOf interrupts.val line) ∧ Leads s (Behind s line r) ⦄ :=
  meets (DeRTOS.Proofs.entry_of_spec interrupts line) (called interrupts line s h)

end

#print axioms computes
#print axioms leaves

end MC.Find.KernelTrap.Entry_of
