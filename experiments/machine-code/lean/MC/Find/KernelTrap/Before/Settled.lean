import MC.Find.KernelTrap.Settled
import MC.Find.Entered
import MC.Find.Meets
import DeRTOS.Proofs.Kernel

/-!
# From 0x80004e26 to behind the loop at 0x80004e2e, against `kernel.settled`

Written by `tools/enter.py`. The code from 0x80004e26 to the loop is straight
and stores nothing; it writes `a0`, `a1`, `a5`, `a6`. `Before` is what the loop's theorem
assumes at the loop, said of the state at 0x80004e26; what that code sets
itself is not in it.
-/

open MC MC.Image.KernelTrap
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.KernelTrap.Settled

/-- At 0x80004e26, before the code that leads to the loop. -/
structure Before (tasks : Slice Task) (last : U64) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = 0x80004e26#32
  r0 : wide (s.get 23#5) (s.get 27#5) = last.val
  count : tasks.val.length = 2
  more : 0 < tasks.val.length
  table : ∀ j (h : 0 + j < tasks.val.length),
    Entry s (if j = 0 then (s.get 2#5 + 216#32) else s.get 20#5) tasks.val[0 + j]

/-- Behind the loop: the result of the model's function in the registers,
and of the state `s0` at 0x80004e26 the memory and every register that
neither the code before the loop nor the loop writes. -/
def Behind (s0 : State) (r : Bool) (s : State) : Prop := s.pc = 0x80004e86#32 ∧ Wrote [5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5] s0 s ∧ (s.get 11#5 = if r then 1#32 else 0#32)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- The code before the loop leads to the loop's first instruction, in
the state that the loop's theorem asks for. -/
theorem reaches (tasks : Slice Task) (last : U64) (s : State) (h : Before tasks last s) :
    Leads s fun u => Head u tasks last (true, 0#usize) u ∧ Wrote [10#5, 11#5, 15#5, 16#5] s u ∧ u.get 16#5 = 1#32 := by
  have hload := h.loaded
  have hpc := h.pc
  walk_to 0x80004e2e#32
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
    | (tidy; done)
    | rfl
    | decide
    | (tidy; simp; done)
    | (tidy; simp [wide]; done)
    | (refine ⟨?_, ?_⟩ <;> (first | (tidy; done) | (tidy; simp [wide]; done)))
  · first
    | ((first | (tidy; done) | (tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE count")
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
    | (tidy; done)
    | rfl
    | decide
    | (tidy; simp; done)
    | (tidy; simp [wide]; done)
    | (refine ⟨?_, ?_⟩ <;> (first | (tidy; done) | (tidy; simp [wide]; done)))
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

/-- From 0x80004e26: where the model's function returns a value, the
machine arrives behind the loop with that value. -/
theorem called (tasks : Slice Task) (last : U64) (s : State) (h : Before tasks last s) :
    Gen.Returns (kernel.settled tasks last) fun r => Leads s (Behind s r) := by
  unfold kernel.settled
  exact returns_after (reaches tasks last s h) fun u ⟨hu, hw, he16⟩ =>
    (loop tasks last true 0#usize u u (Or.inl hu)).imp fun r hr =>
      Leads.then hr fun v ⟨hpc, hw2, hv⟩ => Leads.here ⟨hpc, Wrote.then hw hw2 (by decide) (by decide), hv⟩

/-- What the code before the loop sets and the loop does not write:
behind the loop as the code before it left it, said of the state `s0`
at 0x80004e26. -/
def Left (s0 s : State) : Prop := s.get 16#5 = 1#32

/-- `called`, and what the registers that the loop keeps hold. -/
theorem leaves (tasks : Slice Task) (last : U64) (s : State) (h : Before tasks last s) :
    Gen.Returns (kernel.settled tasks last) fun r => Leads s fun u => Behind s r u ∧ Left s u := by
  unfold kernel.settled
  exact returns_after (reaches tasks last s h) fun u ⟨hu, hw, he16⟩ =>
    (loop tasks last true 0#usize u u (Or.inl hu)).imp fun r hr =>
      Leads.then hr fun v ⟨hpc, hw2, hv⟩ => Leads.here ⟨⟨hpc, Wrote.then hw hw2 (by decide) (by decide), hv⟩, (hw2.get (by decide)).trans he16⟩

section
open DeRTOS.Spec DeRTOS.Proofs

/-- With what is proven of the source: from 0x80004e26 the model's
function returns a value, the specification of the core holds of it
(`settled_spec`), and the machine arrives behind the loop with it. -/
theorem computes (tasks : Slice Task) (last : U64) (s : State) (h : Before tasks last s) :
    kernel.settled tasks last ⦃ r =>
      (r = true ↔ ∀ t ∈ tasks.val, ∀ w, wakeTime t = some w → last.val ≤ w) ∧ Leads s (Behind s r) ⦄ :=
  meets (DeRTOS.Proofs.settled_spec tasks last) (called tasks last s h)

end

#print axioms computes
#print axioms leaves

end MC.Find.KernelTrap.Settled
