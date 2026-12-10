import MC.Find.KernelTrap.Before.Bound
import MC.Find.KernelTrap.Before.Deepest2
import MC.Find.Chain
import DeRTOS.Proofs.Kernel

/-!
# From 0x800058d8 to 0x80005a46, against `idle.rest`

Written by `tools/chain.py`. The model's function calls 2 functions
with a loop each: `idle.bound`, `idle.deepest`. The machine's code for
them is the stretches `Bound`, `Deepest2` and the code between them,
which is followed here: its branches are decided by the results, and
where it passes a loop by because the table is empty, the model's
function returns what its loop began with.
-/

open MC MC.Image.KernelTrap
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.KernelTrap.ChainRestSomeAt

/-- At 0x800058d8: what the first stretch asks for, and of what the later
ones ask for the lines that neither the code nor an earlier result makes
true. -/
structure Before (tasks : Slice task.Task) (interrupts : Slice config.Interrupt) (sleeps : Slice config.SleepState) («at» : Std.U64) (now : Std.U64) (s : State) : Prop where
  first : Bound.Before tasks (Slice.len sleeps) s
  in_at : wide (s.get 27#5) (s.get 20#5) = «at».val
  in_now : wide (s.get 25#5) (s.get 26#5) = now.val
  deepest2_table : ∀ j (h : 0 + j < sleeps.val.length), Deepest2.Entry s (s.get 24#5 + BitVec.ofNat 32 (8 * j)) sleeps.val[0 + j]

/-- Where the ways meet again: for each result of the model's function
what the machine holds, and of the state `s0` at 0x800058d8 the memory
and every register that nothing on the way writes. -/
def Behind (s0 : State) (r : ((Option Usize) × (Option U64))) (s : State) : Prop :=
  s.pc = 0x80005a46#32 ∧ Wrote [5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 24#5] s0 s ∧ ((∃ depth i2, r = (some depth, some i2) ∧ s.get 12#5 = 1#32 ∧ s.get 13#5 = 1#32 ∧ (s.get 5#5).toNat = depth.val ∧ wide (s.get 11#5) (s.get 10#5) = i2.val))

/-- With an empty table the model's function returns what it gives its
loop to begin with. -/
theorem deepest2_empty (sleeps : Slice SleepState) (bound : Usize) (spare : Option U64) (hz : sleeps.val.length = 0) :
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
0x800058d8 to 0x80005a46 with that value. -/
theorem chain (tasks : Slice task.Task) (interrupts : Slice config.Interrupt) (sleeps : Slice config.SleepState) («at» : Std.U64) (now : Std.U64) (s : State) (h : Before tasks interrupts sleeps «at» now s) :
    Gen.Returns (idle.rest tasks interrupts sleeps (some «at») now) fun r => Leads s (Behind s r) := by
  unfold idle.rest
  simp only []
  have hc : Wrote [5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 24#5] s s := Wrote.none _ _
  refine Gen.Returns.bind (returns_of_spec (DeRTOS.Proofs.span_spec now «at»)) fun spare hspare => ?_
  refine returns_then (Bound.called tasks (Slice.len sleeps) s h.first) fun i1 u0 hq0 => ?_
  obtain ⟨hpc0, hw0, hv0⟩ := hq0
  try obtain ⟨hv0, ht0⟩ := hv0
  have hc0 : Wrote [5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 24#5] s u0 := Wrote.then (zs := [5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 24#5]) hc hw0 (by decide) (by decide)
  have hload0 : Loaded u0.mem entry code := hw0.1 ▸ h.first.loaded
  have hg0_2 : u0.get 2#5 = s.get 2#5 := hc0.get (by decide)
  have hg0_20 : u0.get 20#5 = s.get 20#5 := hc0.get (by decide)
  have hg0_22 : u0.get 22#5 = s.get 22#5 := hc0.get (by decide)
  have hg0_24 : u0.get 24#5 = s.get 24#5 := hw0.get (by decide)
  have hg0_25 : u0.get 25#5 = s.get 25#5 := hc0.get (by decide)
  have hg0_26 : u0.get 26#5 = s.get 26#5 := hc0.get (by decide)
  have hg0_27 : u0.get 27#5 = s.get 27#5 := hc0.get (by decide)
  have link1 : Leads u0 fun w1 =>
      (sleeps.val.length = 0 ∧ ∀ i2 : U64, ((0#u64).val ≤ «at».val ∧ i2.val = «at».val - (0#u64).val) → Behind s (some 0#usize, some i2) w1) ∨
      (Deepest2.Before sleeps i1 (some spare) w1 ∧ Wrote [5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 24#5] s w1) := by
    walk_all 0x80005a46#32, 0x800059dc#32
    all_goals (
      subst_vars
      refine Leads.here ?_
      try beta_reduce
      first
      | (refine Or.inl ⟨?_, fun i2 hi2 => show Behind s (some 0#usize, some i2) _ from ⟨by tidy, by wrote_since hc0, ⟨_, _, rfl, ?_, ?_, ?_, ?_⟩⟩⟩
         · (have := h.in_at; have := h.in_now; have := (by (have := h.first.value; simp only [Slice.len_val] at this; exact this) : (s.get 22#5).toNat = sleeps.val.length); have := h.first.more; first | bv_omega | omega | scalar_tac)
         · first | (tidy; done) | (tidy; simp only [put_word_same]; done)
         · first | (tidy; done) | (tidy; simp only [put_word_same]; done)
         · first | (tidy; done) | (tidy; exact hv1) | (tidy; rw [ht1]; exact hv1) | (tidy; simp only [put_word_same]; done) | (tidy; simp only [put_word_same]; exact hv1) | (tidy; simp only [put_word_same]; rw [ht1]; exact hv1) | (tidy; rfl) | (tidy; simp only [put_word_same]; rfl) | (tidy; simp [put_word_same]; done) | (tidy; scalar_tac)
         · first | (tidy; have := h.in_at; have := h.in_now; have := (by (have := h.first.value; simp only [Slice.len_val] at this; exact this) : (s.get 22#5).toNat = sleeps.val.length); have := h.first.more; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))
      | (refine Or.inr ⟨⟨by is_loaded, by tidy, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wrote_since hc0⟩
         · first | (tidy; done) | (tidy; exact hv0) | (have := h.in_at; have := h.in_now; have := (by (have := h.first.value; simp only [Slice.len_val] at this; exact this) : (s.get 22#5).toNat = sleeps.val.length); have := h.first.more; first | bv_omega | omega | scalar_tac) | (tidy; have := h.in_at; have := h.in_now; have := (by (have := h.first.value; simp only [Slice.len_val] at this; exact this) : (s.get 22#5).toNat = sleeps.val.length); have := h.first.more; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (refine ⟨_, rfl, ?_⟩; (tidy; have := h.in_at; have := h.in_now; have := (by (have := h.first.value; simp only [Slice.len_val] at this; exact this) : (s.get 22#5).toNat = sleeps.val.length); have := h.first.more; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))
         · first | (tidy; done) | (tidy; exact hv0) | (have := h.in_at; have := h.in_now; have := (by (have := h.first.value; simp only [Slice.len_val] at this; exact this) : (s.get 22#5).toNat = sleeps.val.length); have := h.first.more; first | bv_omega | omega | scalar_tac) | (tidy; have := h.in_at; have := h.in_now; have := (by (have := h.first.value; simp only [Slice.len_val] at this; exact this) : (s.get 22#5).toNat = sleeps.val.length); have := h.first.more; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (refine ⟨_, rfl, ?_⟩; (tidy; have := h.in_at; have := h.in_now; have := (by (have := h.first.value; simp only [Slice.len_val] at this; exact this) : (s.get 22#5).toNat = sleeps.val.length); have := h.first.more; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))
         · first | (tidy; done) | (tidy; exact hv0) | (have := h.in_at; have := h.in_now; have := (by (have := h.first.value; simp only [Slice.len_val] at this; exact this) : (s.get 22#5).toNat = sleeps.val.length); have := h.first.more; first | bv_omega | omega | scalar_tac) | (tidy; have := h.in_at; have := h.in_now; have := (by (have := h.first.value; simp only [Slice.len_val] at this; exact this) : (s.get 22#5).toNat = sleeps.val.length); have := h.first.more; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (refine ⟨_, rfl, ?_⟩; (tidy; have := h.in_at; have := h.in_now; have := (by (have := h.first.value; simp only [Slice.len_val] at this; exact this) : (s.get 22#5).toNat = sleeps.val.length); have := h.first.more; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))
         · first | (tidy; done) | (tidy; exact hv0) | (have := h.in_at; have := h.in_now; have := (by (have := h.first.value; simp only [Slice.len_val] at this; exact this) : (s.get 22#5).toNat = sleeps.val.length); have := h.first.more; first | bv_omega | omega | scalar_tac) | (tidy; have := h.in_at; have := h.in_now; have := (by (have := h.first.value; simp only [Slice.len_val] at this; exact this) : (s.get 22#5).toNat = sleeps.val.length); have := h.first.more; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (refine ⟨_, rfl, ?_⟩; (tidy; have := h.in_at; have := h.in_now; have := (by (have := h.first.value; simp only [Slice.len_val] at this; exact this) : (s.get 22#5).toNat = sleeps.val.length); have := h.first.more; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))
         · first | (tidy; done) | (tidy; exact hv0) | (have := h.in_at; have := h.in_now; have := (by (have := h.first.value; simp only [Slice.len_val] at this; exact this) : (s.get 22#5).toNat = sleeps.val.length); have := h.first.more; first | bv_omega | omega | scalar_tac) | (tidy; have := h.in_at; have := h.in_now; have := (by (have := h.first.value; simp only [Slice.len_val] at this; exact this) : (s.get 22#5).toNat = sleeps.val.length); have := h.first.more; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (refine ⟨_, rfl, ?_⟩; (tidy; have := h.in_at; have := h.in_now; have := (by (have := h.first.value; simp only [Slice.len_val] at this; exact this) : (s.get 22#5).toNat = sleeps.val.length); have := h.first.more; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))
         · first
           | ((first | (tidy; done) | (tidy; exact hv0) | (have := h.in_at; have := h.in_now; have := (by (have := h.first.value; simp only [Slice.len_val] at this; exact this) : (s.get 22#5).toNat = sleeps.val.length); have := h.first.more; first | bv_omega | omega | scalar_tac) | (tidy; have := h.in_at; have := h.in_now; have := (by (have := h.first.value; simp only [Slice.len_val] at this; exact this) : (s.get 22#5).toNat = sleeps.val.length); have := h.first.more; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (refine ⟨_, rfl, ?_⟩; (tidy; have := h.in_at; have := h.in_now; have := (by (have := h.first.value; simp only [Slice.len_val] at this; exact this) : (s.get 22#5).toNat = sleeps.val.length); have := h.first.more; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE deepest2_table")
           | (tidy; exact h.deepest2_table)
           | (tidy; simp only [Slice.len_val]; exact h.deepest2_table)
           | exact Steps.of_eq h.deepest2_table (by tidy) (by tidy) rfl
           | (intro j hj; exact (h.deepest2_table j hj).of_word (fun a => by tidy; exact hc0.word a) (by tidy; exact hc0.1) (by tidy) rfl)))
  refine returns_after link1 fun w1 hl1 => ?_
  rcases hl1 with ⟨hz1, he1⟩ | ⟨hb1, hcw1⟩
  · rw [deepest2_empty sleeps i1 (some spare) hz1]
    refine Gen.Returns.bind (p := fun r => r = (0#usize, 0#u64)) (Gen.Returns.ok_iff.mpr rfl) fun r hr => ?_
    subst hr
    refine Gen.Returns.bind (sub_returns _ _) fun i2 hi2 => ?_
    exact Gen.Returns.ok_iff.mpr (Leads.here (he1 i2 hi2))
  · skip
    refine returns_then (Deepest2.called sleeps i1 (some spare) w1 hb1) fun r1 u1 hq1 => ?_
    obtain ⟨depth, wake⟩ := r1
    obtain ⟨hpc1, hw1, hv1⟩ := hq1
    try obtain ⟨hv1, ht1⟩ := hv1
    have hc1 : Wrote [5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 24#5] s u1 := Wrote.then (zs := [5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 24#5]) hcw1 hw1 (by decide) (by decide)
    have hload1 : Loaded u1.mem entry code := hw1.1 ▸ hb1.loaded
    have hg1_2 : u1.get 2#5 = s.get 2#5 := hc1.get (by decide)
    have hg1_20 : u1.get 20#5 = s.get 20#5 := hc1.get (by decide)
    have hg1_22 : u1.get 22#5 = s.get 22#5 := hc1.get (by decide)
    have hg1_25 : u1.get 25#5 = s.get 25#5 := hc1.get (by decide)
    have hg1_26 : u1.get 26#5 = s.get 26#5 := hc1.get (by decide)
    have hg1_27 : u1.get 27#5 = s.get 27#5 := hc1.get (by decide)
    refine Gen.Returns.bind (sub_returns _ _) fun i2 hi2 => ?_
    refine Gen.Returns.ok_iff.mpr ?_
    walk_all 0x80005a46#32, 0x800061b8#32
    all_goals (
      subst_vars
      first
      | (refine Leads.here ⟨by tidy, by wrote_since hc1, ⟨_, _, rfl, ?_, ?_, ?_, ?_⟩⟩
         · first | (tidy; done) | (tidy; simp only [put_word_same]; done)
         · first | (tidy; done) | (tidy; simp only [put_word_same]; done)
         · first | (tidy; done) | (tidy; exact hv1) | (tidy; rw [ht1]; exact hv1) | (tidy; simp only [put_word_same]; done) | (tidy; simp only [put_word_same]; exact hv1) | (tidy; simp only [put_word_same]; rw [ht1]; exact hv1) | (tidy; rfl) | (tidy; simp only [put_word_same]; rfl) | (tidy; simp [put_word_same]; done) | (tidy; scalar_tac)
         · first | (tidy; have := h.in_at; have := h.in_now; have := (by (have := h.first.value; simp only [Slice.len_val] at this; exact this) : (s.get 22#5).toNat = sleeps.val.length); have := h.first.more; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))
      | (exfalso; have := h.in_at; have := h.in_now; have := (by (have := h.first.value; simp only [Slice.len_val] at this; exact this) : (s.get 22#5).toNat = sleeps.val.length); have := h.first.more; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))

section
open DeRTOS.Spec DeRTOS.Proofs

/-- With what is proven of the source (`rest_spec`). -/
theorem computes (tasks : Slice task.Task) (interrupts : Slice config.Interrupt) (sleeps : Slice config.SleepState) («at» : Std.U64) (now : Std.U64) (s : State) (h : Before tasks interrupts sleeps «at» now s) :
    idle.rest tasks interrupts sleeps (some «at») now ⦃ r =>
      (Rest tasks.val interrupts.val sleeps.val (deadline (some «at»)) now.val (answer r.1) (deadline r.2)) ∧ Leads s (Behind s r) ⦄ :=
  meets (DeRTOS.Proofs.rest_spec tasks interrupts sleeps (some «at») now) (chain tasks interrupts sleeps «at» now s h)

end

#print axioms computes

end MC.Find.KernelTrap.ChainRestSomeAt
