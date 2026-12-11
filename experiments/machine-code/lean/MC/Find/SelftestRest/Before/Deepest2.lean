import MC.Find.SelftestRest.Deepest2
import MC.Find.Entered
import MC.Find.Meets
import DeRTOS.Proofs.Kernel

/-!
# From 0x80007a98 to behind the loop at 0x80007aa6, against `idle.deepest`

Written by `tools/enter.py`. The code from 0x80007a98 to the loop is straight
and stores nothing; it writes `t1`, `a1`, `a2`, `a7`. `Before` is what the loop's theorem
assumes at the loop, said of the state at 0x80007a98; what that code sets
itself is not in it.
-/

open MC MC.Image.SelftestRest
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.SelftestRest.Deepest2

/-- At 0x80007a98, before the code that leads to the loop. -/
structure Before (sleeps : Slice SleepState) (bound : Usize) (spare : Option U64) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = 0x80007a98#32
  value : (s.get 7#5).toNat = 0 ∧ wide (s.get 28#5) (s.get 31#5) = (0#u64).val
  r0 : (s.get 9#5).toNat = bound.val
  r1 : ∃ x, spare = some x ∧ wide ((s.get 6#5 + 4294967295#32) &&& s.get 5#5) ((s.get 6#5 + 4294967295#32) &&& s.get 17#5) = x.val
  len : (s.get 16#5).toNat = sleeps.val.length
  more : 0 < sleeps.val.length
  table : ∀ j (h : 0 + j < sleeps.val.length),
    Entry s (s.get 15#5 + BitVec.ofNat 32 (8 * j)) sleeps.val[0 + j]

/-- Behind the loop: the result of the model's function in the registers,
and of the state `s0` at 0x80007a98 the memory and every register that
neither the code before the loop nor the loop writes. -/
def Behind (s0 : State) (r : Usize × U64) (s : State) : Prop := s.pc = 0x80007ace#32 ∧ Wrote [6#5, 7#5, 8#5, 11#5, 12#5, 13#5, 14#5, 15#5, 17#5, 28#5, 31#5] s0 s ∧ ((s.get 7#5).toNat = r.1.val ∧ wide (s.get 28#5) (s.get 31#5) = r.2.val)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- The code before the loop leads to the loop's first instruction, in
the state that the loop's theorem asks for. -/
theorem reaches (sleeps : Slice SleepState) (bound : Usize) (spare : Option U64) (s : State) (h : Before sleeps bound spare s) :
    Leads s fun u => Head u sleeps bound spare (0#usize, 0#u64, 0#usize) u ∧ Wrote [6#5, 11#5, 12#5, 17#5] s u ∧ u.get 6#5 = ((s.get 6#5 + 4294967295#32) &&& s.get 17#5) ∧ u.get 17#5 = ((s.get 6#5 + 4294967295#32) &&& s.get 5#5) := by
  have hload := h.loaded
  have hpc := h.pc
  walk_to 0x80007aa6#32
  subst_vars
  refine Leads.here ?_
  try beta_reduce
  refine ⟨⟨by is_loaded, by tidy, Wrote.none _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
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
    | (tidy; done)
    | rfl
    | decide
    | (tidy; simp; done)
    | (tidy; simp [wide]; done)
    | (refine ⟨?_, ?_⟩ <;> (first | (tidy; done) | (tidy; simp [wide]; done)))
  · first
    | ((first | (tidy; done) | (tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE len")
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
  · tidy

/-- From 0x80007a98: where the model's function returns a value, the
machine arrives behind the loop with that value. -/
theorem called (sleeps : Slice SleepState) (bound : Usize) (spare : Option U64) (s : State) (h : Before sleeps bound spare s) :
    Gen.Returns (idle.deepest sleeps bound spare) fun r => Leads s (Behind s r) := by
  unfold idle.deepest
  exact returns_after (reaches sleeps bound spare s h) fun u ⟨hu, hw, he6, he17⟩ =>
    (loop sleeps bound spare 0#usize 0#u64 0#usize u u (Or.inl hu)).imp fun r hr =>
      Leads.then hr fun v ⟨hpc, hw2, hv⟩ => Leads.here ⟨hpc, Wrote.then hw hw2 (by decide) (by decide), hv⟩

/-- What the code before the loop sets and the loop does not write:
behind the loop as the code before it left it, said of the state `s0`
at 0x80007a98. -/
def Left (s0 s : State) : Prop := s.get 6#5 = ((s0.get 6#5 + 4294967295#32) &&& s0.get 17#5) ∧ s.get 17#5 = ((s0.get 6#5 + 4294967295#32) &&& s0.get 5#5)

/-- `called`, and what the registers that the loop keeps hold. -/
theorem leaves (sleeps : Slice SleepState) (bound : Usize) (spare : Option U64) (s : State) (h : Before sleeps bound spare s) :
    Gen.Returns (idle.deepest sleeps bound spare) fun r => Leads s fun u => Behind s r u ∧ Left s u := by
  unfold idle.deepest
  exact returns_after (reaches sleeps bound spare s h) fun u ⟨hu, hw, he6, he17⟩ =>
    (loop sleeps bound spare 0#usize 0#u64 0#usize u u (Or.inl hu)).imp fun r hr =>
      Leads.then hr fun v ⟨hpc, hw2, hv⟩ => Leads.here ⟨⟨hpc, Wrote.then hw hw2 (by decide) (by decide), hv⟩, (hw2.get (by decide)).trans he6, (hw2.get (by decide)).trans he17⟩

section
open DeRTOS.Spec DeRTOS.Proofs

/-- With what is proven of the source: from 0x80007a98 the model's
function returns a value, the specification of the core holds of it
(`deepest_spec`), and the machine arrives behind the loop with it. -/
theorem computes (sleeps : Slice SleepState) (bound : Usize) (spare : Option U64) (s : State) (h : Before sleeps bound spare s) :
    idle.deepest sleeps bound spare ⦃ r =>
      (DeepestUpTo sleeps.val bound.val (deadline spare) sleeps.val.length r.1.val r.2.val) ∧ Leads s (Behind s r) ⦄ :=
  meets (DeRTOS.Proofs.deepest_spec sleeps bound spare) (called sleeps bound spare s h)

end

#print axioms computes
#print axioms leaves

end MC.Find.SelftestRest.Deepest2
