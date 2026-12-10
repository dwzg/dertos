import MC.Find.KernelTrap.Before.Expected
import MC.Find.KernelTrap.Before.Bound2
import MC.Find.KernelTrap.Before.Deepest
import MC.Find.Chain
import DeRTOS.Proofs.Kernel

/-!
# From 0x8000592e to 0x80005b32, against `idle.rest`

Written by `tools/chain.py`. The model's function calls 3 functions
with a loop each: `idle.expected`, `idle.bound`, `idle.deepest`. The machine's code for
them is the stretches `Expected`, `Bound2`, `Deepest` and the code between them,
which is followed here: its branches are decided by the results, and
where it passes a loop by because the table is empty, the model's
function returns what its loop began with.
-/

open MC MC.Image.KernelTrap
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.KernelTrap.ChainRest

/-- At 0x8000592e: what the first stretch asks for, and of what the later
ones ask for the lines that neither the code nor an earlier result makes
true. -/
structure Before (tasks : Slice task.Task) (interrupts : Slice config.Interrupt) (sleeps : Slice config.SleepState) (now : Std.U64) (s : State) : Prop where
  first : Expected.Before interrupts tasks s
  bound2_value : (s.get 22#5).toNat = sleeps.val.length
  bound2_rest : Steps (s.get 2#5 + 444#32) (s.get 2#5 + 604#32) 80 (tasks.val.length - 0)
  bound2_table : ∀ j (h : 0 + j < tasks.val.length), Bound2.Entry s ((s.get 2#5 + 444#32) + BitVec.ofNat 32 (80 * j)) tasks.val[0 + j]
  clear : Apart entry code.size (s.get 2#5 + 72#32) 4

/-- Where the ways meet again: for each result of the model's function
what the machine holds, and of the state `s0` at 0x8000592e the memory outside one word of the stack
and every register that nothing on the way writes. -/
def Behind (s0 : State) (r : ((Option Usize) × (Option U64))) (s : State) : Prop :=
  s.pc = 0x80005b32#32 ∧ WroteIn [9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5] (s0.get 2#5 + 72#32) 4 s0 s ∧ ((∃ depth, r = (some depth, none) ∧ s.word (s0.get 2#5 + 72#32) = 1#32 ∧ (s.get 9#5).toNat = depth.val) ∨ (r = (none, none) ∧ s.word (s0.get 2#5 + 72#32) = 0#32))

/-- With an empty table the model's function returns what it gives its
loop to begin with. -/
theorem deepest_empty (sleeps : Slice SleepState) (bound : Usize) (spare : Option U64) (hz : sleeps.val.length = 0) :
    idle.deepest sleeps bound spare = ok (0#usize, 0#u64) := by
  unfold idle.deepest idle.deepest_loop
  rw [loop.eq_1]
  simp [idle.deepest_loop.body, hz]

set_option hygiene false in
/-- What the machine wrote since the first state, where `base` says it of
the state that a walk began in. -/
local macro "wrote_since " base:term : tactic => `(tactic| (
  (repeat (with_reducible first | refine WroteIn.jump ?_ _ | refine WroteIn.set ?_ (by decide) _ | refine WroteIn.put ?_ _ _ ?_ | refine Wrote.jump ?_ _ | refine Wrote.set ?_ (by decide) _))
  all_goals first | exact $base | exact Wrote.inside $base _ _ | (simp; done) | bv_omega))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
/-- Where the model's function returns a value, the machine gets from
0x8000592e to 0x80005b32 with that value. -/
theorem chain (tasks : Slice task.Task) (interrupts : Slice config.Interrupt) (sleeps : Slice config.SleepState) (now : Std.U64) (s : State) (h : Before tasks interrupts sleeps now s) :
    Gen.Returns (idle.rest tasks interrupts sleeps none now) fun r => Leads s (Behind s r) := by
  unfold idle.rest
  simp only []
  have hc : Wrote [9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5] s s := Wrote.none _ _
  have hclear := h.clear
  refine returns_then (Expected.called interrupts tasks s h.first) fun b u0 hq0 => ?_
  obtain ⟨hpc0, hw0, hv0⟩ := hq0
  try obtain ⟨hv0, ht0⟩ := hv0
  have hc0 : Wrote [9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5] s u0 := Wrote.then (zs := [9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5]) hc hw0 (by decide) (by decide)
  have hload0 : Loaded u0.mem entry code := hw0.1 ▸ h.first.loaded
  have hg0_2 : u0.get 2#5 = s.get 2#5 := hc0.get (by decide)
  have hg0_22 : u0.get 22#5 = s.get 22#5 := hc0.get (by decide)
  cases b
  · try simp only [Bool.false_eq_true, ↓reduceIte] at hv0 ⊢
    refine Gen.Returns.ok_iff.mpr ?_
    walk_to 0x80005b32#32
    subst_vars
    refine Leads.here ⟨by tidy, by wrote_since hc0, Or.inr (⟨rfl, ?_⟩)⟩
    · first | (tidy; done) | (tidy; simp only [put_word_same]; done)
  · try simp only [↓reduceIte] at hv0 ⊢
    have link1 : Leads u0 fun w1 =>
        (Bound2.Before tasks (Slice.len sleeps) w1 ∧ Wrote [9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5] s w1) := by
      walk_to 0x8000596c#32
      all_goals (
        subst_vars
        refine Leads.here ?_
        try beta_reduce
        first
        | (refine ⟨⟨by is_loaded, by tidy, ?_, ?_, ?_, ?_⟩, by wrote_since hc0⟩
           · first
             | ((first | (tidy; done) | (tidy; exact hv0) | (have := h.first.more; have := h.first.rows; first | bv_omega | omega | scalar_tac) | (tidy; have := h.first.more; have := h.first.rows; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (refine ⟨_, rfl, ?_⟩; (tidy; have := h.first.more; have := h.first.rows; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE bound2_value")
             | (tidy; exact h.bound2_value)
             | (tidy; simp only [Slice.len_val]; exact h.bound2_value)
             | exact Steps.of_eq h.bound2_value (by tidy) (by tidy) rfl
             | (intro j hj; exact (h.bound2_value j hj).of_word (fun a => by tidy; exact hc0.word a) (by tidy; exact hc0.1) (by tidy) rfl)
           · first
             | ((first | (tidy; done) | (tidy; exact hv0) | (have := h.bound2_value; have := h.first.more; have := h.first.rows; first | bv_omega | omega | scalar_tac) | (tidy; have := h.bound2_value; have := h.first.more; have := h.first.rows; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (refine ⟨_, rfl, ?_⟩; (tidy; have := h.bound2_value; have := h.first.more; have := h.first.rows; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE bound2_rest")
             | (tidy; exact h.bound2_rest)
             | (tidy; simp only [Slice.len_val]; exact h.bound2_rest)
             | exact Steps.of_eq h.bound2_rest (by tidy) (by tidy) rfl
             | (intro j hj; exact (h.bound2_rest j hj).of_word (fun a => by tidy; exact hc0.word a) (by tidy; exact hc0.1) (by tidy) rfl)
           · first | (tidy; done) | (tidy; exact hv0) | (have := h.bound2_value; have := h.first.more; have := h.first.rows; first | bv_omega | omega | scalar_tac) | (tidy; have := h.bound2_value; have := h.first.more; have := h.first.rows; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (refine ⟨_, rfl, ?_⟩; (tidy; have := h.bound2_value; have := h.first.more; have := h.first.rows; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))
           · first
             | ((first | (tidy; done) | (tidy; exact hv0) | (have := h.bound2_value; have := h.first.more; have := h.first.rows; first | bv_omega | omega | scalar_tac) | (tidy; have := h.bound2_value; have := h.first.more; have := h.first.rows; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (refine ⟨_, rfl, ?_⟩; (tidy; have := h.bound2_value; have := h.first.more; have := h.first.rows; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE bound2_table")
             | (tidy; exact h.bound2_table)
             | (tidy; simp only [Slice.len_val]; exact h.bound2_table)
             | exact Steps.of_eq h.bound2_table (by tidy) (by tidy) rfl
             | (intro j hj; exact (h.bound2_table j hj).of_word (fun a => by tidy; exact hc0.word a) (by tidy; exact hc0.1) (by tidy) rfl)))
    refine returns_after link1 fun w1 hl1 => ?_
    obtain ⟨hb1, hcw1⟩ := hl1
    refine returns_then (Bound2.called tasks (Slice.len sleeps) w1 hb1) fun i1 u1 hq1 => ?_
    obtain ⟨hpc1, hw1, hv1⟩ := hq1
    try obtain ⟨hv1, ht1⟩ := hv1
    have hc1 : Wrote [9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5] s u1 := Wrote.then (zs := [9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5]) hcw1 hw1 (by decide) (by decide)
    have hload1 : Loaded u1.mem entry code := hw1.1 ▸ hb1.loaded
    have hg1_2 : u1.get 2#5 = s.get 2#5 := hc1.get (by decide)
    have hg1_22 : u1.get 22#5 = s.get 22#5 := hc1.get (by decide)
    have link2 : Leads u1 fun w2 =>
        (sleeps.val.length = 0 ∧ Behind s (some 0#usize, none) w2) ∨
        (Deepest.Before sleeps i1 none w2 ∧ WroteIn [9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5] (s.get 2#5 + 72#32) 4 s w2 ∧ w2.word (s.get 2#5 + 72#32) = 1#32) := by
      walk_all 0x80005b32#32, 0x800059a8#32
      all_goals (
        subst_vars
        refine Leads.here ?_
        try beta_reduce
        first
        | (refine Or.inl ⟨?_, show Behind s (some 0#usize, none) _ from ⟨by tidy, by wrote_since hc1, Or.inl ⟨_, rfl, ?_, ?_⟩⟩⟩
           · (have := h.bound2_value; have := h.first.more; have := h.first.rows; first | bv_omega | omega | scalar_tac)
           · first | (tidy; done) | (tidy; simp only [put_word_same]; done)
           · first | (tidy; done) | (tidy; exact hv2) | (tidy; rw [ht2]; exact hv2) | (tidy; simp only [put_word_same]; done) | (tidy; simp only [put_word_same]; exact hv2) | (tidy; simp only [put_word_same]; rw [ht2]; exact hv2) | (tidy; rfl) | (tidy; simp only [put_word_same]; rfl) | (tidy; simp [put_word_same]; done) | (tidy; scalar_tac))
        | (refine Or.inr ⟨⟨by is_loaded, by tidy, ?_, ?_, ?_, ?_⟩, by wrote_since hc1, ?_⟩
           · first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (have := h.bound2_value; have := h.first.more; have := h.first.rows; first | bv_omega | omega | scalar_tac) | (tidy; have := h.bound2_value; have := h.first.more; have := h.first.rows; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (refine ⟨_, rfl, ?_⟩; (tidy; have := h.bound2_value; have := h.first.more; have := h.first.rows; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))
           · first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (have := h.bound2_value; have := h.first.more; have := h.first.rows; first | bv_omega | omega | scalar_tac) | (tidy; have := h.bound2_value; have := h.first.more; have := h.first.rows; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (refine ⟨_, rfl, ?_⟩; (tidy; have := h.bound2_value; have := h.first.more; have := h.first.rows; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))
           · first
             | ((first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (have := h.first.more; have := h.first.rows; first | bv_omega | omega | scalar_tac) | (tidy; have := h.first.more; have := h.first.rows; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (refine ⟨_, rfl, ?_⟩; (tidy; have := h.first.more; have := h.first.rows; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE deepest_len")
             | (tidy; exact h.bound2_value)
             | (tidy; simp only [Slice.len_val]; exact h.bound2_value)
             | exact Steps.of_eq h.bound2_value (by tidy) (by tidy) rfl
             | (intro j hj; exact (h.bound2_value j hj).of_word (fun a => by tidy; exact hc1.word a) (by tidy; exact hc1.1) (by tidy) rfl)
           · first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (have := h.bound2_value; have := h.first.more; have := h.first.rows; first | bv_omega | omega | scalar_tac) | (tidy; have := h.bound2_value; have := h.first.more; have := h.first.rows; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (refine ⟨_, rfl, ?_⟩; (tidy; have := h.bound2_value; have := h.first.more; have := h.first.rows; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))
           · first | (tidy; done) | (tidy; simp only [put_word_same]; done)))
    refine returns_after link2 fun w2 hl2 => ?_
    rcases hl2 with ⟨hz2, he2⟩ | ⟨hb2, hcw2, hf2_0⟩
    · rw [deepest_empty sleeps i1 none hz2]
      refine Gen.Returns.bind (p := fun r => r = (0#usize, 0#u64)) (Gen.Returns.ok_iff.mpr rfl) fun r hr => ?_
      subst hr
      exact Gen.Returns.ok_iff.mpr (Leads.here (he2))
    · skip
      refine returns_then (Deepest.called sleeps i1 none w2 hb2) fun r2 u2 hq2 => ?_
      obtain ⟨depth, _x2⟩ := r2
      obtain ⟨hpc2, hw2, hv2⟩ := hq2
      try obtain ⟨hv2, ht2⟩ := hv2
      have hc2 : WroteIn [9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5] (s.get 2#5 + 72#32) 4 s u2 := WroteIn.then (zs := [9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5]) hcw2 (hw2.inside _ _) (by decide) (by decide)
      have hload2 : Loaded u2.mem entry code := hw2.1 ▸ hb2.loaded
      have hg2_2 : u2.get 2#5 = s.get 2#5 := hc2.get (by decide)
      have hg2_22 : u2.get 22#5 = s.get 22#5 := hc2.get (by decide)
      have hk2_0 : u2.word (s.get 2#5 + 72#32) = 1#32 := (hw2.word _).trans hf2_0
      refine Gen.Returns.ok_iff.mpr ?_
      walk_to 0x80005b32#32
      subst_vars
      refine Leads.here ⟨by tidy, by wrote_since hc2, Or.inl ⟨_, rfl, ?_, ?_⟩⟩
      · first | (tidy; done) | (tidy; simp only [put_word_same]; done) | (tidy; exact hk2_0)
      · first | (tidy; done) | (tidy; exact hv2) | (tidy; rw [ht2]; exact hv2) | (tidy; simp only [put_word_same]; done) | (tidy; simp only [put_word_same]; exact hv2) | (tidy; simp only [put_word_same]; rw [ht2]; exact hv2) | (tidy; rfl) | (tidy; simp only [put_word_same]; rfl) | (tidy; simp [put_word_same]; done) | (tidy; scalar_tac)

section
open DeRTOS.Spec DeRTOS.Proofs

/-- With what is proven of the source (`rest_spec`). -/
theorem computes (tasks : Slice task.Task) (interrupts : Slice config.Interrupt) (sleeps : Slice config.SleepState) (now : Std.U64) (s : State) (h : Before tasks interrupts sleeps now s) :
    idle.rest tasks interrupts sleeps none now ⦃ r =>
      (Rest tasks.val interrupts.val sleeps.val (deadline none) now.val (answer r.1) (deadline r.2)) ∧ Leads s (Behind s r) ⦄ :=
  meets (DeRTOS.Proofs.rest_spec tasks interrupts sleeps none now) (chain tasks interrupts sleeps now s h)

end

#print axioms computes

end MC.Find.KernelTrap.ChainRest
