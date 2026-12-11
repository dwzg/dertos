import MC.Find.SelftestRest.Before.Bound
import MC.Find.SelftestRest.Before.Deepest
import MC.Find.SelftestRest.Before.Expected
import MC.Find.Frame
import DeRTOS.Proofs.Kernel

/-!
# `idle.rest`, from its first instruction to its return

Written by `tools/whole.py`. The model's function calls 3 functions
with a loop each: `idle.expected`, `idle.bound`, `idle.deepest`. The machine's code for
them is the stretches `Expected`, `Bound`, `Deepest`; the code around them makes
a frame of 16 bytes, saves s0, s1 in it and loads them back, and stores
the result where `a0` says. Where a table may be empty both cases are
taken: the stretch, or the code that passes its loop by.
-/

open MC MC.Image.SelftestRest
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.SelftestRest.WholeRest

def Told0 (w : Word → Word) (p : Word) : Option Std.Usize → Prop
  | .none => w (p) = 0#32
  | .some x1 => w (p) = 1#32 ∧ (w (p + 4#32)).toNat = x1.val

def Told1 (w : Word → Word) (p : Word) : Option Std.U64 → Prop
  | .none => w (p + 8#32) = 0#32 ∧ w (p + 12#32) = 0#32
  | .some x2 => w (p + 8#32) = 1#32 ∧ w (p + 12#32) = 0#32 ∧ wide (w (p + 16#32)) (w (p + 20#32)) = x2.val

/-- At the first instruction: where the arguments are, what the
stretches ask for that the code does not make, and where the frame and the
result lie. -/
structure Before (tasks : Slice task.Task) (interrupts : Slice config.Interrupt) (sleeps : Slice config.SleepState) (now : Std.U64) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = 0x8000797c#32
  given_0 : s.get 17#5 = 0#32
  given_1 : (s.get 14#5).toNat = interrupts.val.length
  given_2 : (s.get 12#5).toNat = tasks.val.length
  given_3 : (s.get 16#5).toNat = sleeps.val.length
  expected_rest : Steps (s.get 13#5 + 4#32) (((s.get 14#5 <<< 3) + (s.get 14#5 <<< 2)) + (s.get 13#5 + 4#32)) 12 (interrupts.val.length - 0)
  expected_table : ∀ j (h : 0 + j < interrupts.val.length), Expected.Entry s ((s.get 13#5 + 4#32) + BitVec.ofNat 32 (12 * j)) interrupts.val[0 + j]
  expected_row : ∀ k (h : k < tasks.val.length), Expected.Row s (s.get 11#5 + BitVec.ofNat 32 (80 * k)) tasks.val[k]
  bound_rest : Steps (s.get 11#5 + 68#32) (((s.get 12#5 <<< 6) + (s.get 12#5 <<< 4)) + (s.get 11#5 + 68#32)) 80 (tasks.val.length - 0)
  bound_table : ∀ j (h : 0 + j < tasks.val.length), Bound.Entry s ((s.get 11#5 + 68#32) + BitVec.ofNat 32 (80 * j)) tasks.val[0 + j]
  apart_expected_table : Apart (s.get 13#5) (12 * interrupts.val.length) (s.get 2#5 + 4294967280#32) 16
  apart_expected_row : Apart (s.get 11#5) (80 * tasks.val.length) (s.get 2#5 + 4294967280#32) 16
  code_frame : Apart entry code.size (s.get 2#5 + 4294967280#32) 16
  code_out : Apart entry code.size (s.get 10#5) 24
  frame_out : Apart (s.get 2#5 + 4294967280#32) 16 (s.get 10#5) 24

/-- Back at the caller: the result where `a0` said, and of the state `s0`
at the first instruction the memory outside the frame and the result, and
every register that the function does not write or loads back. -/
def Back (s0 : State) (r : ((Option Usize) × (Option U64))) (s : State) : Prop :=
  s.pc = s0.get 1#5 &&& 4294967294#32 ∧
  WroteAll [5#5, 6#5, 7#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 17#5, 28#5, 31#5] [(s0.get 2#5 + 4294967280#32, 16), (s0.get 10#5, 24)] s0 s ∧
  Told0 s.word (s0.get 10#5) r.1 ∧ Told1 s.word (s0.get 10#5) r.2

/-- With an empty table the model's function returns what it gives its
loop to begin with. -/
theorem expected_empty (interrupts : Slice Interrupt) (tasks : Slice task.Task) (hz : interrupts.val.length = 0) :
    idle.expected tasks interrupts = ok false := by
  unfold idle.expected idle.expected_loop
  rw [loop.eq_1]
  simp [idle.expected_loop.body, hz]

/-- With an empty table the model's function returns what it gives its
loop to begin with. -/
theorem bound_empty (tasks : Slice Task) (least : Usize) (hz : tasks.val.length = 0) :
    idle.bound tasks least = ok least := by
  unfold idle.bound idle.bound_loop
  rw [loop.eq_1]
  simp [idle.bound_loop.body, hz]

/-- With an empty table the model's function returns what it gives its
loop to begin with. -/
theorem deepest_empty (sleeps : Slice SleepState) (bound : Usize) (spare : Option U64) (hz : sleeps.val.length = 0) :
    idle.deepest sleeps bound spare = ok (0#usize, 0#u64) := by
  unfold idle.deepest idle.deepest_loop
  rw [loop.eq_1]
  simp [idle.deepest_loop.body, hz]

set_option hygiene false in
/-- What the machine wrote since the first state, before the frame is left. -/
local macro "wrote_since " base:term : tactic => `(tactic| (
  (repeat (with_reducible first | refine WroteIn.jump ?_ _ | refine WroteIn.set ?_ (by decide) _ | refine WroteIn.put ?_ _ _ ?_ | refine Wrote.jump ?_ _ | refine Wrote.set ?_ (by decide) _))
  all_goals first | exact $base | exact Wrote.inside $base _ _ | (simp; done) | bv_omega))

set_option hygiene false in
/-- What the machine wrote since the first state, at the return: stores
into the frame and the result, and registers loaded back. -/
local macro "wrote_all " base:term : tactic => `(tactic| (
  repeat (with_reducible first
    | refine WroteAll.jump ?_ _
    | (refine WroteAll.set ?_ ?hr _; case hr => decide)
    | (refine WroteAll.back ?_ (by decide) _ ?hv; case hv => (simp (disch := first | bv_omega | fail) only [hfo.word_left]; tidy; done))
    | (refine WroteAll.put ?_ _ _ (List.mem_cons_self ..) ?hb; case hb => bv_omega)
    | (refine WroteAll.put ?_ _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ?hb; case hb => bv_omega))
  exact (($base).all (List.mem_cons_self ..)).wider (by decide)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 25600000 in
/-- Where the model's function returns a value, the machine gets from the
first instruction back to the caller with that value. -/
theorem returns (tasks : Slice task.Task) (interrupts : Slice config.Interrupt) (sleeps : Slice config.SleepState) (now : Std.U64) (s : State) (h : Before tasks interrupts sleeps now s) :
    Gen.Returns (idle.rest tasks interrupts sleeps none now) fun r => Leads s (Back s r) := by
  unfold idle.rest
  simp only []
  have hc : WroteIn [2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 17#5, 28#5, 31#5] (s.get 2#5 + 4294967280#32) 16 s s := WroteIn.none _ _ _ _
  have hload := h.loaded
  have hpc := h.pc
  have hcf := h.code_frame
  have hco := h.code_out
  have hfo := h.frame_out
  have hgiven_0 := h.given_0
  have hgiven_1 := h.given_1
  have hgiven_2 := h.given_2
  have hgiven_3 := h.given_3
  by_cases hz0 : interrupts.val.length = 0
  · rw [expected_empty interrupts tasks hz0]
    refine Gen.Returns.bind (p := fun r => r = false) (Gen.Returns.ok_iff.mpr rfl) fun r hr => ?_
    subst hr
    try simp only []
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Gen.Returns.ok_iff.mpr ?_
    walk_out
    all_goals (
      subst_vars
      first
      | (refine Leads.here (show Back s (none, none) _ from ⟨by tidy, by wrote_all hc, ?_⟩)
         simp only [Told0, Told1]
         tidy
         all_goals (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead,
           State.put_word_off, h.frame_out.word_right, State.put_word_same, and_self, and_true, true_and])
         all_goals (repeat' refine And.intro ?_ ?_)
         all_goals first | (tidy; done) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; first | bv_omega | omega | scalar_tac))
      | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
  · skip
    have link0 : Leads s fun w0 =>
        (Expected.Before interrupts tasks w0 ∧ WroteIn [2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 17#5, 28#5, 31#5] (s.get 2#5 + 4294967280#32) 16 s w0 ∧ w0.get 2#5 = s.get 2#5 + 4294967280#32 ∧ w0.word (s.get 2#5 + 4294967292#32) = s.get 8#5 ∧ w0.word (s.get 2#5 + 4294967288#32) = s.get 9#5 ∧ w0.get 1#5 = s.get 1#5 ∧ w0.get 10#5 = s.get 10#5 ∧ w0.get 11#5 = s.get 11#5 ∧ w0.get 12#5 = s.get 12#5 ∧ w0.get 13#5 = s.get 13#5 ∧ w0.get 14#5 = s.get 14#5 ∧ w0.get 16#5 = s.get 16#5 ∧ w0.get 17#5 = s.get 17#5) := by
      walk_all 0x800079a6#32
      all_goals (
        subst_vars
        first
        | (refine Leads.here ⟨⟨by is_loaded, by tidy, ?_, ?_, ?_, ?_, ?_⟩, by wrote_since hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
           · first
             | ((try clear hexpected_rest); (first | (tidy; done) | (have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; first | bv_omega | omega | scalar_tac) | (tidy; have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE expected_rest")
             | ((first
                 | (tidy; done)
                 | (tidy; exact h.expected_rest)
                 | (tidy; simp only [Slice.len_val]; exact h.expected_rest)
                 | (tidy; simp only [Slice.len_val]; done)
                 | exact Steps.of_eq h.expected_rest (by tidy) (by tidy) rfl); trace "BOUND expected_rest")
           · (have := hz0; omega)
           · intro j hj
             exact (h.expected_table j hj).kept (Kept.of_eq (WroteIn.kept (rs := [2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 17#5, 28#5, 31#5]) (by wrote_since hc) (Apart.row h.apart_expected_table (by omega))) (by bv_omega)) (by tidy) rfl
           · first
             | ((try clear hgiven_2); (first | (tidy; done) | (have := h.given_0; have := h.given_1; have := h.given_3; first | bv_omega | omega | scalar_tac) | (tidy; have := h.given_0; have := h.given_1; have := h.given_3; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.given_0; have := h.given_1; have := h.given_3; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE given_2")
             | ((first
                 | (tidy; done)
                 | (tidy; exact h.given_2)
                 | (tidy; simp only [Slice.len_val]; exact h.given_2)
                 | (tidy; simp only [Slice.len_val]; done)
                 | exact Steps.of_eq h.given_2 (by tidy) (by tidy) rfl); trace "BOUND given_2")
           · intro j hj
             exact (h.expected_row j hj).kept (Kept.of_eq (WroteIn.kept (rs := [2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 17#5, 28#5, 31#5]) (by wrote_since hc) (Apart.row h.apart_expected_row (by omega))) (by bv_omega)) (by tidy) rfl
           · tidy
           · tidy
           · tidy
           · tidy
           · tidy
           · tidy
           · tidy
           · tidy
           · tidy
           · tidy
           · tidy)
        | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
    refine returns_after link0 fun w0 hl0 => ?_
    obtain ⟨hb0, hcw0, hf0_0, hf0_1, hf0_2, hf0_3, hf0_4, hf0_5, hf0_6, hf0_7, hf0_8, hf0_9, hf0_10⟩ := hl0
    refine returns_then (Expected.called interrupts tasks w0 hb0) fun b u0 hq0 => ?_
    obtain ⟨hpc0, hw0, hv0⟩ := hq0
    try obtain ⟨hv0, ht0⟩ := hv0
    have hc0 : WroteIn [2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 17#5, 28#5, 31#5] (s.get 2#5 + 4294967280#32) 16 s u0 := WroteIn.then (zs := [2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 17#5, 28#5, 31#5]) hcw0 (hw0.inside _ _) (by decide) (by decide)
    have hload0 : Loaded u0.mem entry code := hw0.1 ▸ hb0.loaded
    have hk0_0 : u0.get 2#5 = s.get 2#5 + 4294967280#32 := (hw0.get (by decide)).trans hf0_0
    have hk0_1 : u0.word (s.get 2#5 + 4294967292#32) = s.get 8#5 := (hw0.word _).trans hf0_1
    have hk0_2 : u0.word (s.get 2#5 + 4294967288#32) = s.get 9#5 := (hw0.word _).trans hf0_2
    have hk0_3 : u0.get 1#5 = s.get 1#5 := (hw0.get (by decide)).trans hf0_3
    have hk0_4 : u0.get 10#5 = s.get 10#5 := (hw0.get (by decide)).trans hf0_4
    have hk0_5 : u0.get 11#5 = s.get 11#5 := (hw0.get (by decide)).trans hf0_5
    have hk0_6 : u0.get 12#5 = s.get 12#5 := (hw0.get (by decide)).trans hf0_6
    have hk0_9 : u0.get 16#5 = s.get 16#5 := (hw0.get (by decide)).trans hf0_9
    have hk0_10 : u0.get 17#5 = s.get 17#5 := (hw0.get (by decide)).trans hf0_10
    cases b
    · try simp only [Bool.false_eq_true, ↓reduceIte] at hv0 ⊢
      refine Gen.Returns.ok_iff.mpr ?_
      walk_out
      all_goals (
        subst_vars
        first
        | (refine Leads.here (show Back s (none, none) _ from ⟨by tidy, by wrote_all hc0, ?_⟩)
           simp only [Told0, Told1]
           tidy
           all_goals (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead,
             State.put_word_off, h.frame_out.word_right, State.put_word_same, and_self, and_true, true_and])
           all_goals (repeat' refine And.intro ?_ ?_)
           all_goals first | (tidy; done) | (tidy; exact hv0) | (tidy; rw [ht0]; exact hv0) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; first | bv_omega | omega | scalar_tac))
        | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
    · try simp only [↓reduceIte] at hv0 ⊢
      by_cases hz1 : tasks.val.length = 0
      · rw [bound_empty tasks (Slice.len sleeps) hz1]
        refine Gen.Returns.bind (p := fun r => r = (Slice.len sleeps)) (Gen.Returns.ok_iff.mpr rfl) fun r hr => ?_
        subst hr
        try simp only []
        by_cases hz2 : sleeps.val.length = 0
        · rw [deepest_empty sleeps (Slice.len sleeps) none hz2]
          refine Gen.Returns.bind (p := fun r => r = (0#usize, 0#u64)) (Gen.Returns.ok_iff.mpr rfl) fun r hr => ?_
          subst hr
          try simp only []
          refine Gen.Returns.ok_iff.mpr ?_
          walk_out
          all_goals (
            subst_vars
            first
            | (refine Leads.here (show Back s (some 0#usize, none) _ from ⟨by tidy, by wrote_all hc0, ?_⟩)
               simp only [Told0, Told1]
               tidy
               all_goals (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead,
                 State.put_word_off, h.frame_out.word_right, State.put_word_same, and_self, and_true, true_and])
               all_goals (repeat' refine And.intro ?_ ?_)
               all_goals first | (tidy; done) | (tidy; exact hv0) | (tidy; rw [ht0]; exact hv0) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; first | bv_omega | omega | scalar_tac))
            | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
        · skip
          have link2 : Leads u0 fun w2 =>
              (Deepest.Before sleeps (Slice.len sleeps) none w2 ∧ WroteIn [2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 17#5, 28#5, 31#5] (s.get 2#5 + 4294967280#32) 16 s w2 ∧ w2.get 2#5 = s.get 2#5 + 4294967280#32 ∧ w2.word (s.get 2#5 + 4294967292#32) = s.get 8#5 ∧ w2.word (s.get 2#5 + 4294967288#32) = s.get 9#5 ∧ w2.get 1#5 = s.get 1#5 ∧ w2.get 10#5 = s.get 10#5 ∧ w2.get 11#5 = s.get 11#5 ∧ w2.get 12#5 = s.get 12#5 ∧ w2.get 16#5 = s.get 16#5 ∧ w2.get 17#5 = s.get 17#5) := by
            walk_all 0x80007a24#32
            all_goals (
              subst_vars
              first
              | (refine Leads.here ⟨⟨by is_loaded, by tidy, ?_, ?_, ?_, ?_⟩, by wrote_since hc0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                 · first | (tidy; done) | (tidy; exact hv0) | (have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; first | bv_omega | omega | scalar_tac) | (tidy; have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))
                 · first | (tidy; done) | (tidy; exact hv0) | (have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; first | bv_omega | omega | scalar_tac) | (tidy; have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))
                 · first
                   | ((try clear hgiven_3); (first | (tidy; done) | (tidy; exact hv0) | (have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac) | (tidy; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE given_3")
                   | ((first
                       | (tidy; done)
                       | (tidy; exact h.given_3)
                       | (tidy; simp only [Slice.len_val]; exact h.given_3)
                       | (tidy; simp only [Slice.len_val]; done)
                       | exact Steps.of_eq h.given_3 (by tidy) (by tidy) rfl); trace "BOUND given_3")
                 · (have := hz2; omega)
                 · tidy
                 · tidy
                 · tidy
                 · tidy
                 · tidy
                 · tidy
                 · tidy
                 · tidy
                 · tidy)
              | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
          refine returns_after link2 fun w2 hl2 => ?_
          obtain ⟨hb2, hcw2, hf2_0, hf2_1, hf2_2, hf2_3, hf2_4, hf2_5, hf2_6, hf2_7, hf2_8⟩ := hl2
          refine returns_then (Deepest.called sleeps (Slice.len sleeps) none w2 hb2) fun r2 u2 hq2 => ?_
          obtain ⟨depth, _x2⟩ := r2
          obtain ⟨hpc2, hw2, hv2⟩ := hq2
          try obtain ⟨hv2, ht2⟩ := hv2
          have hc2 : WroteIn [2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 17#5, 28#5, 31#5] (s.get 2#5 + 4294967280#32) 16 s u2 := WroteIn.then (zs := [2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 17#5, 28#5, 31#5]) hcw2 (hw2.inside _ _) (by decide) (by decide)
          have hload2 : Loaded u2.mem entry code := hw2.1 ▸ hb2.loaded
          have hk2_0 : u2.get 2#5 = s.get 2#5 + 4294967280#32 := (hw2.get (by decide)).trans hf2_0
          have hk2_1 : u2.word (s.get 2#5 + 4294967292#32) = s.get 8#5 := (hw2.word _).trans hf2_1
          have hk2_2 : u2.word (s.get 2#5 + 4294967288#32) = s.get 9#5 := (hw2.word _).trans hf2_2
          have hk2_3 : u2.get 1#5 = s.get 1#5 := (hw2.get (by decide)).trans hf2_3
          have hk2_4 : u2.get 10#5 = s.get 10#5 := (hw2.get (by decide)).trans hf2_4
          have hk2_7 : u2.get 16#5 = s.get 16#5 := (hw2.get (by decide)).trans hf2_7
          have hk2_8 : u2.get 17#5 = s.get 17#5 := (hw2.get (by decide)).trans hf2_8
          refine Gen.Returns.ok_iff.mpr ?_
          walk_out
          all_goals (
            subst_vars
            first
            | (refine Leads.here (show Back s (some depth, none) _ from ⟨by tidy, by wrote_all hc2, ?_⟩)
               simp only [Told0, Told1]
               tidy
               all_goals (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead,
                 State.put_word_off, h.frame_out.word_right, State.put_word_same, and_self, and_true, true_and])
               all_goals (repeat' refine And.intro ?_ ?_)
               all_goals first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rw [ht2]; exact hv2) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; first | bv_omega | omega | scalar_tac))
            | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
      · skip
        have link1 : Leads u0 fun w1 =>
            (Bound.Before tasks (Slice.len sleeps) w1 ∧ WroteIn [2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 17#5, 28#5, 31#5] (s.get 2#5 + 4294967280#32) 16 s w1 ∧ w1.get 2#5 = s.get 2#5 + 4294967280#32 ∧ w1.word (s.get 2#5 + 4294967292#32) = s.get 8#5 ∧ w1.word (s.get 2#5 + 4294967288#32) = s.get 9#5 ∧ w1.get 1#5 = s.get 1#5 ∧ w1.get 10#5 = s.get 10#5 ∧ w1.get 11#5 = s.get 11#5 ∧ w1.get 12#5 = s.get 12#5 ∧ w1.get 16#5 = s.get 16#5 ∧ w1.get 17#5 = s.get 17#5) := by
          walk_all 0x800079e2#32
          all_goals (
            subst_vars
            first
            | (refine Leads.here ⟨⟨by is_loaded, by tidy, ?_, ?_, ?_, ?_⟩, by wrote_since hc0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
               · first
                 | ((try clear hgiven_3); (first | (tidy; done) | (tidy; exact hv0) | (have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac) | (tidy; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE given_3")
                 | ((first
                     | (tidy; done)
                     | (tidy; exact h.given_3)
                     | (tidy; simp only [Slice.len_val]; exact h.given_3)
                     | (tidy; simp only [Slice.len_val]; done)
                     | exact Steps.of_eq h.given_3 (by tidy) (by tidy) rfl); trace "BOUND given_3")
               · first
                 | ((try clear hbound_rest); (first | (tidy; done) | (tidy; exact hv0) | (have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; first | bv_omega | omega | scalar_tac) | (tidy; have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE bound_rest")
                 | ((first
                     | (tidy; done)
                     | (tidy; exact h.bound_rest)
                     | (tidy; simp only [Slice.len_val]; exact h.bound_rest)
                     | (tidy; simp only [Slice.len_val]; done)
                     | exact Steps.of_eq h.bound_rest (by tidy) (by tidy) rfl); trace "BOUND bound_rest")
               · (have := hz1; omega)
               · intro j hj
                 exact (h.bound_table j hj).kept (Kept.of_eq (WroteIn.kept (rs := [2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 17#5, 28#5, 31#5]) (by wrote_since hc0) (Apart.row h.apart_expected_row (by omega))) (by bv_omega)) (by tidy) rfl
               · tidy
               · tidy
               · tidy
               · tidy
               · tidy
               · tidy
               · tidy
               · tidy
               · tidy)
            | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
        refine returns_after link1 fun w1 hl1 => ?_
        obtain ⟨hb1, hcw1, hf1_0, hf1_1, hf1_2, hf1_3, hf1_4, hf1_5, hf1_6, hf1_7, hf1_8⟩ := hl1
        refine returns_then (Bound.called tasks (Slice.len sleeps) w1 hb1) fun i1 u1 hq1 => ?_
        obtain ⟨hpc1, hw1, hv1⟩ := hq1
        try obtain ⟨hv1, ht1⟩ := hv1
        have hc1 : WroteIn [2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 17#5, 28#5, 31#5] (s.get 2#5 + 4294967280#32) 16 s u1 := WroteIn.then (zs := [2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 17#5, 28#5, 31#5]) hcw1 (hw1.inside _ _) (by decide) (by decide)
        have hload1 : Loaded u1.mem entry code := hw1.1 ▸ hb1.loaded
        have hk1_0 : u1.get 2#5 = s.get 2#5 + 4294967280#32 := (hw1.get (by decide)).trans hf1_0
        have hk1_1 : u1.word (s.get 2#5 + 4294967292#32) = s.get 8#5 := (hw1.word _).trans hf1_1
        have hk1_2 : u1.word (s.get 2#5 + 4294967288#32) = s.get 9#5 := (hw1.word _).trans hf1_2
        have hk1_3 : u1.get 1#5 = s.get 1#5 := (hw1.get (by decide)).trans hf1_3
        have hk1_4 : u1.get 10#5 = s.get 10#5 := (hw1.get (by decide)).trans hf1_4
        have hk1_7 : u1.get 16#5 = s.get 16#5 := (hw1.get (by decide)).trans hf1_7
        have hk1_8 : u1.get 17#5 = s.get 17#5 := (hw1.get (by decide)).trans hf1_8
        by_cases hz2 : sleeps.val.length = 0
        · rw [deepest_empty sleeps i1 none hz2]
          refine Gen.Returns.bind (p := fun r => r = (0#usize, 0#u64)) (Gen.Returns.ok_iff.mpr rfl) fun r hr => ?_
          subst hr
          try simp only []
          refine Gen.Returns.ok_iff.mpr ?_
          walk_out
          all_goals (
            subst_vars
            first
            | (refine Leads.here (show Back s (some 0#usize, none) _ from ⟨by tidy, by wrote_all hc1, ?_⟩)
               simp only [Told0, Told1]
               tidy
               all_goals (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead,
                 State.put_word_off, h.frame_out.word_right, State.put_word_same, and_self, and_true, true_and])
               all_goals (repeat' refine And.intro ?_ ?_)
               all_goals first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; first | bv_omega | omega | scalar_tac))
            | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
        · skip
          have link2 : Leads u1 fun w2 =>
              (Deepest.Before sleeps i1 none w2 ∧ WroteIn [2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 17#5, 28#5, 31#5] (s.get 2#5 + 4294967280#32) 16 s w2 ∧ w2.get 2#5 = s.get 2#5 + 4294967280#32 ∧ w2.word (s.get 2#5 + 4294967292#32) = s.get 8#5 ∧ w2.word (s.get 2#5 + 4294967288#32) = s.get 9#5 ∧ w2.get 1#5 = s.get 1#5 ∧ w2.get 10#5 = s.get 10#5 ∧ w2.get 16#5 = s.get 16#5 ∧ w2.get 17#5 = s.get 17#5) := by
            walk_all 0x80007a24#32
            all_goals (
              subst_vars
              first
              | (refine Leads.here ⟨⟨by is_loaded, by tidy, ?_, ?_, ?_, ?_⟩, by wrote_since hc1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                 · first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; first | bv_omega | omega | scalar_tac) | (tidy; have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))
                 · first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; first | bv_omega | omega | scalar_tac) | (tidy; have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))
                 · first
                   | ((try clear hgiven_3); (first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac) | (tidy; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE given_3")
                   | ((first
                       | (tidy; done)
                       | (tidy; exact h.given_3)
                       | (tidy; simp only [Slice.len_val]; exact h.given_3)
                       | (tidy; simp only [Slice.len_val]; done)
                       | exact Steps.of_eq h.given_3 (by tidy) (by tidy) rfl); trace "BOUND given_3")
                 · (have := hz2; omega)
                 · tidy
                 · tidy
                 · tidy
                 · tidy
                 · tidy
                 · tidy
                 · tidy)
              | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
          refine returns_after link2 fun w2 hl2 => ?_
          obtain ⟨hb2, hcw2, hf2_0, hf2_1, hf2_2, hf2_3, hf2_4, hf2_5, hf2_6⟩ := hl2
          refine returns_then (Deepest.called sleeps i1 none w2 hb2) fun r2 u2 hq2 => ?_
          obtain ⟨depth, _x2⟩ := r2
          obtain ⟨hpc2, hw2, hv2⟩ := hq2
          try obtain ⟨hv2, ht2⟩ := hv2
          have hc2 : WroteIn [2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 17#5, 28#5, 31#5] (s.get 2#5 + 4294967280#32) 16 s u2 := WroteIn.then (zs := [2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 17#5, 28#5, 31#5]) hcw2 (hw2.inside _ _) (by decide) (by decide)
          have hload2 : Loaded u2.mem entry code := hw2.1 ▸ hb2.loaded
          have hk2_0 : u2.get 2#5 = s.get 2#5 + 4294967280#32 := (hw2.get (by decide)).trans hf2_0
          have hk2_1 : u2.word (s.get 2#5 + 4294967292#32) = s.get 8#5 := (hw2.word _).trans hf2_1
          have hk2_2 : u2.word (s.get 2#5 + 4294967288#32) = s.get 9#5 := (hw2.word _).trans hf2_2
          have hk2_3 : u2.get 1#5 = s.get 1#5 := (hw2.get (by decide)).trans hf2_3
          have hk2_4 : u2.get 10#5 = s.get 10#5 := (hw2.get (by decide)).trans hf2_4
          have hk2_5 : u2.get 16#5 = s.get 16#5 := (hw2.get (by decide)).trans hf2_5
          have hk2_6 : u2.get 17#5 = s.get 17#5 := (hw2.get (by decide)).trans hf2_6
          refine Gen.Returns.ok_iff.mpr ?_
          walk_out
          all_goals (
            subst_vars
            first
            | (refine Leads.here (show Back s (some depth, none) _ from ⟨by tidy, by wrote_all hc2, ?_⟩)
               simp only [Told0, Told1]
               tidy
               all_goals (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead,
                 State.put_word_off, h.frame_out.word_right, State.put_word_same, and_self, and_true, true_and])
               all_goals (repeat' refine And.intro ?_ ?_)
               all_goals first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rw [ht2]; exact hv2) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; first | bv_omega | omega | scalar_tac))
            | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.given_0; have := h.given_1; have := h.given_2; have := h.given_3; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))

section
open DeRTOS.Spec DeRTOS.Proofs

/-- With what is proven of the source (`rest_spec`). -/
theorem computes (tasks : Slice task.Task) (interrupts : Slice config.Interrupt) (sleeps : Slice config.SleepState) (now : Std.U64) (s : State) (h : Before tasks interrupts sleeps now s) :
    idle.rest tasks interrupts sleeps none now ⦃ r =>
      (Rest tasks.val interrupts.val sleeps.val (deadline none) now.val (answer r.1) (deadline r.2)) ∧ Leads s (Back s r) ⦄ :=
  meets (DeRTOS.Proofs.rest_spec tasks interrupts sleeps none now) (returns tasks interrupts sleeps now s h)

end

#print axioms computes

end MC.Find.SelftestRest.WholeRest
