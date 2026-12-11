import MC.Find.KernelTrap.Waits_permitted
import MC.Find.Entered
import MC.Find.Meets
import DeRTOS.Proofs.Kernel

/-!
# From 0x80004ea0 to behind the loop at 0x80004ea8, against `kernel.waits_permitted`

Written by `tools/enter.py`. The code from 0x80004ea0 to the loop is straight
and stores nothing; it writes `s0`, `s1`, `a2`, `a7`. `Before` is what the loop's theorem
assumes at the loop, said of the state at 0x80004ea0; what that code sets
itself is not in it.
-/

open MC MC.Image.KernelTrap
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.KernelTrap.Waits_permitted

/-- At 0x80004ea0, before the code that leads to the loop. -/
structure Before (tasks : Slice Task) (channels : Slice config.Channel) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = 0x80004ea0#32
  count : tasks.val.length = 2
  more : 0 < tasks.val.length
  turn : s.get 5#5 = BitVec.ofNat 32 0
  one0 : s.get 13#5 = BitVec.ofNat 32 0
  table : ∀ j (h : 0 + j < tasks.val.length),
    Entry s (if j = 0 then (s.get 2#5 + 216#32) else s.get 20#5) tasks.val[0 + j]
  inner_more : 0 < channels.val.length
  inner_rest : Steps (s.get 16#5) (s.get 12#5 + s.get 16#5) 8 channels.val.length
  inner_table : ∀ j (h : j < channels.val.length),
    MC.Find.KernelTrap.Permitted.Entry s (s.get 16#5 + BitVec.ofNat 32 (8 * j)) channels.val[j]
  guard0 : s.get 18#5 ≠ 0#32

/-- Behind the loop: the result of the model's function in the registers,
and of the state `s0` at 0x80004ea0 the memory and every register that
neither the code before the loop nor the loop writes. -/
def Behind (s0 : State) (r : Bool) (s : State) : Prop := s.pc = 0x80004eec#32 ∧ Wrote [5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 17#5] s0 s ∧ (s.get 9#5 = if r then 1#32 else 0#32)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- The code before the loop leads to the loop's first instruction, in
the state that the loop's theorem asks for. -/
theorem reaches (tasks : Slice Task) (channels : Slice config.Channel) (s : State) (h : Before tasks channels s) :
    Leads s fun u => Head u tasks channels (true, 0#usize) u ∧ Wrote [8#5, 9#5, 12#5, 17#5] s u ∧ u.get 12#5 = (s.get 12#5 + s.get 16#5) ∧ u.get 17#5 = 6#32 := by
  have hload := h.loaded
  have hpc := h.pc
  walk_to 0x80004ea8#32
  subst_vars
  refine Leads.here ?_
  try beta_reduce
  refine ⟨⟨by is_loaded, by tidy, Wrote.none _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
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
    | ((first | (tidy; done) | (tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE turn")
    | (tidy; exact h.turn)
    | (have hf := h.turn; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.turn; bv_omega)
        | exact Steps.of_eq h.turn (by tidy) (by tidy) rfl
    | (intro a b; exact (h.turn a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.turn a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.turn a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.turn a; bv_omega))
        | exact h.turn
  · first
    | ((first | (tidy; done) | (tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE one0")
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
  · first
    | ((first | (tidy; done) | (tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE inner_more")
    | (tidy; exact h.inner_more)
    | (have hf := h.inner_more; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.inner_more; bv_omega)
        | exact Steps.of_eq h.inner_more (by tidy) (by tidy) rfl
    | (intro a b; exact (h.inner_more a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.inner_more a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.inner_more a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.inner_more a; bv_omega))
        | exact h.inner_more
  · first
    | ((first | (tidy; done) | (tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE inner_rest")
    | (tidy; exact h.inner_rest)
    | (have hf := h.inner_rest; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.inner_rest; bv_omega)
        | exact Steps.of_eq h.inner_rest (by tidy) (by tidy) rfl
    | (intro a b; exact (h.inner_rest a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.inner_rest a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.inner_rest a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.inner_rest a; bv_omega))
        | exact h.inner_rest
  · first
    | ((first | (tidy; done) | (tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE inner_table")
    | (tidy; exact h.inner_table)
    | (have hf := h.inner_table; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.inner_table; bv_omega)
        | exact Steps.of_eq h.inner_table (by tidy) (by tidy) rfl
    | (intro a b; exact (h.inner_table a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.inner_table a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.inner_table a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.inner_table a; bv_omega))
        | exact h.inner_table
  · first
    | ((first | (tidy; done) | (tidy; done) | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE guard0")
    | (tidy; exact h.guard0)
    | (have hf := h.guard0; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.guard0; bv_omega)
        | exact Steps.of_eq h.guard0 (by tidy) (by tidy) rfl
    | (intro a b; exact (h.guard0 a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.guard0 a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.guard0 a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.guard0 a; bv_omega))
        | exact h.guard0
  · (repeat (with_reducible first | refine Wrote.jump ?_ _ | refine Wrote.set ?_ (by decide) _)); exact Wrote.none _ _
  · tidy
  · tidy

/-- From 0x80004ea0: where the model's function returns a value, the
machine arrives behind the loop with that value. -/
theorem called (tasks : Slice Task) (channels : Slice config.Channel) (s : State) (h : Before tasks channels s) :
    Gen.Returns (kernel.waits_permitted tasks channels) fun r => Leads s (Behind s r) := by
  unfold kernel.waits_permitted
  exact returns_after (reaches tasks channels s h) fun u ⟨hu, hw, he12, he17⟩ =>
    (loop tasks channels true 0#usize u u (Or.inl hu)).imp fun r hr =>
      Leads.then hr fun v ⟨hpc, hw2, hv⟩ => Leads.here ⟨hpc, Wrote.then hw hw2 (by decide) (by decide), hv⟩

/-- What the code before the loop sets and the loop does not write:
behind the loop as the code before it left it, said of the state `s0`
at 0x80004ea0. -/
def Left (s0 s : State) : Prop := s.get 12#5 = (s0.get 12#5 + s0.get 16#5) ∧ s.get 17#5 = 6#32

/-- `called`, and what the registers that the loop keeps hold. -/
theorem leaves (tasks : Slice Task) (channels : Slice config.Channel) (s : State) (h : Before tasks channels s) :
    Gen.Returns (kernel.waits_permitted tasks channels) fun r => Leads s fun u => Behind s r u ∧ Left s u := by
  unfold kernel.waits_permitted
  exact returns_after (reaches tasks channels s h) fun u ⟨hu, hw, he12, he17⟩ =>
    (loop tasks channels true 0#usize u u (Or.inl hu)).imp fun r hr =>
      Leads.then hr fun v ⟨hpc, hw2, hv⟩ => Leads.here ⟨⟨hpc, Wrote.then hw hw2 (by decide) (by decide), hv⟩, (hw2.get (by decide)).trans he12, (hw2.get (by decide)).trans he17⟩

section
open DeRTOS.Spec DeRTOS.Proofs

/-- With what is proven of the source: from 0x80004ea0 the model's
function returns a value, the specification of the core holds of it
(`waits_permitted_spec`), and the machine arrives behind the loop with it. -/
theorem computes (tasks : Slice Task) (channels : Slice config.Channel) (s : State) (h : Before tasks channels s) :
    kernel.waits_permitted tasks channels ⦃ r =>
      (r = true ↔ WaitsPermitted tasks.val channels.val) ∧ Leads s (Behind s r) ⦄ :=
  meets (DeRTOS.Proofs.waits_permitted_spec tasks channels) (called tasks channels s h)

end

#print axioms computes
#print axioms leaves

end MC.Find.KernelTrap.Waits_permitted
