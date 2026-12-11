import MC.Find.SelftestConsistent.Before.Attentive
import MC.Find.SelftestConsistent.Before.Most_urgent_call
import MC.Find.SelftestConsistent.Before.Settled
import MC.Find.SelftestConsistent.Before.Waits_permitted
import MC.Find.Frame
import DeRTOS.Proofs.Kernel

/-!
# `kernel.consistent`, from its first instruction to its return

Written by `tools/whole.py`. The model's function calls 4 functions
with a loop each: `kernel.settled`, `kernel.waits_permitted`, `kernel.attentive`, `sched.most_urgent`. The machine's code for
them is the stretches `Settled`, `Waits_permitted`, `Attentive`, `Most_urgent_call`; the code around them makes
a frame of 32 bytes, saves ra, s0, s1, s2, s3, s4, s5 in it and loads them back, and leaves
the result in `a0`. Where a table may be empty both cases are
taken: the stretch, or the code that passes its loop by.
-/

open MC MC.Image.SelftestConsistent
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.SelftestConsistent.WholeConsistentSomeTid

/-- At the first instruction: where the arguments are, what the
stretches ask for that the code does not make, and where the frame lies
. -/
structure Before (tasks : Slice task.Task) (channels : Slice config.Channel) (tid : Std.Usize) (last : Std.U64) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = 0x80008032#32
  given_0 : s.get 14#5 = 1#32
  given_1 : (s.get 15#5).toNat = tid.val
  given_2 : (s.get 11#5).toNat = tasks.val.length
  settled_r0 : wide (s.get 16#5) (s.get 17#5) = last.val
  settled_rest : Steps (s.get 10#5 + 32#32) ((s.get 10#5 + 32#32) + ((s.get 11#5 <<< 4) + (s.get 11#5 <<< 6))) 80 (tasks.val.length - 0)
  settled_table : ∀ j (h : 0 + j < tasks.val.length), Settled.Entry s ((s.get 10#5 + 32#32) + BitVec.ofNat 32 (80 * j)) tasks.val[0 + j]
  waits_permitted_table : ∀ j (h : j < tasks.val.length), Waits_permitted.Entry s (s.get 10#5 + BitVec.ofNat 32 (80 * j)) tasks.val[j]
  waits_permitted_inner_more : 0 < channels.val.length
  waits_permitted_inner_rest : Steps (s.get 12#5 + 4#32) ((s.get 12#5 + 4#32) + (s.get 13#5 <<< 3)) 8 channels.val.length
  waits_permitted_inner_table : ∀ j (h : j < channels.val.length), MC.Find.SelftestConsistent.Permitted.Entry s ((s.get 12#5 + 4#32) + BitVec.ofNat 32 (8 * j)) channels.val[j]
  waits_permitted_guard0 : s.get 13#5 ≠ 0#32
  attentive_rest : Steps (s.get 10#5 + 72#32) ((((s.get 11#5 <<< 4) + (s.get 11#5 <<< 6))) + (s.get 10#5 + 72#32)) 80 (tasks.val.length - 0)
  attentive_table : ∀ j (h : 0 + j < tasks.val.length), Attentive.Entry s ((s.get 10#5 + 72#32) + BitVec.ofNat 32 (80 * j)) tasks.val[0 + j]
  most_urgent_call_callee : Loaded s.mem MC.Image.SelftestUrgent.entry MC.Image.SelftestUrgent.code
  most_urgent_call_r0 : MC.Find.SelftestUrgent.Most_urgent.Given ((0#32)) (s.get 13#5) none
  most_urgent_call_table : ∀ j (h : 0 + j < tasks.val.length), MC.Find.SelftestUrgent.Most_urgent.Entry s ((s.get 10#5 + 76#32) + BitVec.ofNat 32 (80 * j)) tasks.val[0 + j]
  most_urgent_call_row : ∀ k (h : k < tasks.val.length), MC.Find.SelftestUrgent.Most_urgent.Row s (s.get 10#5 + BitVec.ofNat 32 (80 * k)) tasks.val[k]
  apart_settled_table : Apart (s.get 10#5) (80 * tasks.val.length) (s.get 2#5 + 4294967264#32) 32
  apart_waits_permitted_inner_table : Apart (s.get 12#5) (8 * channels.val.length) (s.get 2#5 + 4294967264#32) 32
  apart_most_urgent_call_callee : Apart MC.Image.SelftestUrgent.entry MC.Image.SelftestUrgent.code.size (s.get 2#5 + 4294967264#32) 32
  code_frame : Apart entry code.size (s.get 2#5 + 4294967264#32) 32

/-- Back at the caller: the result in `a0`, and of the state `s0`
at the first instruction the memory outside the frame, and
every register that the function does not write or loads back. -/
def Back (s0 : State) (r : Bool) (s : State) : Prop :=
  s.pc = s0.get 1#5 &&& 4294967294#32 ∧
  WroteAll [5#5, 6#5, 7#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 28#5, 29#5, 30#5, 31#5] [(s0.get 2#5 + 4294967264#32, 32)] s0 s ∧
  s.get 10#5 = if r then 1#32 else 0#32

/-- With an empty table the model's function returns what it gives its
loop to begin with. -/
theorem settled_empty (tasks : Slice Task) (last : U64) (hz : tasks.val.length = 0) :
    kernel.settled tasks last = ok true := by
  unfold kernel.settled kernel.settled_loop
  rw [loop.eq_1]
  simp [kernel.settled_loop.body, hz]

/-- With an empty table the model's function returns what it gives its
loop to begin with. -/
theorem waits_permitted_empty (tasks : Slice Task) (channels : Slice config.Channel) (hz : tasks.val.length = 0) :
    kernel.waits_permitted tasks channels = ok true := by
  unfold kernel.waits_permitted kernel.waits_permitted_loop
  rw [loop.eq_1]
  simp [kernel.waits_permitted_loop.body, hz]

/-- With an empty table the model's function returns what it gives its
loop to begin with. -/
theorem attentive_empty (tasks : Slice Task) (hz : tasks.val.length = 0) :
    kernel.attentive tasks = ok true := by
  unfold kernel.attentive kernel.attentive_loop
  rw [loop.eq_1]
  simp [kernel.attentive_loop.body, hz]

/-- With an empty table the model's function returns what it gives its
loop to begin with. -/
theorem most_urgent_empty (tasks : Slice Task) (receiver : Option Usize) (hz : tasks.val.length = 0) :
    sched.most_urgent tasks receiver = ok none := by
  unfold sched.most_urgent sched.most_urgent_loop
  rw [loop.eq_1]
  simp [sched.most_urgent_loop.body, hz]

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
    | (refine WroteAll.back ?_ (by decide) _ ?hv; case hv => (tidy; done))
    | (refine WroteAll.put ?_ _ _ (List.mem_cons_self ..) ?hb; case hb => bv_omega)
    | (refine WroteAll.put ?_ _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ?hb; case hb => bv_omega))
  exact (($base).all (List.mem_cons_self ..)).wider (by decide)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 25600000 in
/-- Where the model's function returns a value, the machine gets from the
first instruction back to the caller with that value. -/
theorem returns (tasks : Slice task.Task) (channels : Slice config.Channel) (tid : Std.Usize) (last : Std.U64) (s : State) (h : Before tasks channels tid last s) :
    Gen.Returns (kernel.consistent tasks channels (some tid) last) fun r => Leads s (Back s r) := by
  unfold kernel.consistent sched.pick_next
  simp only []
  have hc : WroteIn [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5] (s.get 2#5 + 4294967264#32) 32 s s := WroteIn.none _ _ _ _
  have hload := h.loaded
  have hpc := h.pc
  have hcf := h.code_frame
  have hgiven_0 := h.given_0
  have hgiven_1 := h.given_1
  have hgiven_2 := h.given_2
  have hsettled_r0 := h.settled_r0
  have hwaits_permitted_inner_more := h.waits_permitted_inner_more
  have hwaits_permitted_guard0 := h.waits_permitted_guard0
  have hmost_urgent_call_r0 := h.most_urgent_call_r0
  by_cases hz0 : tasks.val.length = 0
  · rw [settled_empty tasks last hz0]
    refine Gen.Returns.bind (p := fun r => r = true) (Gen.Returns.ok_iff.mpr rfl) fun r hr => ?_
    subst hr
    try simp only []
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hz1 : tasks.val.length = 0
    · rw [waits_permitted_empty tasks channels hz1]
      refine Gen.Returns.bind (p := fun r => r = true) (Gen.Returns.ok_iff.mpr rfl) fun r hr => ?_
      subst hr
      try simp only []
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hz2 : tasks.val.length = 0
      · rw [attentive_empty tasks hz2]
        refine Gen.Returns.bind (p := fun r => r = true) (Gen.Returns.ok_iff.mpr rfl) fun r hr => ?_
        subst hr
        try simp only []
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hz3 : tasks.val.length = 0
        · rw [most_urgent_empty tasks none hz3]
          refine Gen.Returns.bind (p := fun r => r = none) (Gen.Returns.ok_iff.mpr rfl) fun r hr => ?_
          subst hr
          try simp only []
          try dsimp only
          refine Gen.Returns.ok_iff.mpr ?_
          walk_out
          all_goals (
            subst_vars
            first
            | (refine Leads.here (show Back s false _ from ⟨by tidy, by wrote_all hc, ?_⟩)
               first | (tidy; done) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
            | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
        · skip
          have link3 : Leads s fun w3 =>
              (Most_urgent_call.Before tasks none w3 ∧ WroteIn [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5] (s.get 2#5 + 4294967264#32) 32 s w3 ∧ w3.get 2#5 = s.get 2#5 + 4294967264#32 ∧ w3.word (s.get 2#5 + 4294967292#32) = s.get 1#5 ∧ w3.word (s.get 2#5 + 4294967288#32) = s.get 8#5 ∧ w3.word (s.get 2#5 + 4294967284#32) = s.get 9#5 ∧ w3.word (s.get 2#5 + 4294967280#32) = s.get 18#5 ∧ w3.word (s.get 2#5 + 4294967276#32) = s.get 19#5 ∧ w3.word (s.get 2#5 + 4294967272#32) = s.get 20#5 ∧ w3.word (s.get 2#5 + 4294967268#32) = s.get 21#5 ∧ w3.get 1#5 = s.get 1#5 ∧ w3.get 10#5 = s.get 10#5 ∧ w3.get 11#5 = s.get 11#5 ∧ w3.get 12#5 = s.get 12#5 ∧ w3.get 13#5 = s.get 13#5 ∧ w3.get 14#5 = s.get 14#5 ∧ w3.get 15#5 = s.get 15#5 ∧ w3.get 16#5 = s.get 16#5 ∧ w3.get 17#5 = s.get 17#5) := by
            walk_all 0x80008162#32
            all_goals (
              subst_vars
              first
              | (refine Leads.here ⟨⟨by is_loaded, by tidy, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wrote_since hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                 · exact Loaded.wrote_in h.most_urgent_call_callee (by wrote_since hc) h.apart_most_urgent_call_callee
                 · first
                   | ((try clear hmost_urgent_call_r0); (first | (tidy; done) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE most_urgent_call_r0")
                   | ((first
                       | (tidy; done)
                       | (tidy; exact h.most_urgent_call_r0)
                       | (tidy; simp only [Slice.len_val]; exact h.most_urgent_call_r0)
                       | (tidy; simp only [Slice.len_val]; done)
                       | exact Steps.of_eq h.most_urgent_call_r0 (by tidy) (by tidy) rfl); trace "BOUND most_urgent_call_r0")
                 · first
                   | ((try clear hgiven_2); (first | (tidy; done) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE given_2")
                   | ((first
                       | (tidy; done)
                       | (tidy; exact h.given_2)
                       | (tidy; simp only [Slice.len_val]; exact h.given_2)
                       | (tidy; simp only [Slice.len_val]; done)
                       | exact Steps.of_eq h.given_2 (by tidy) (by tidy) rfl); trace "BOUND given_2")
                 · intro j hj
                   exact (h.most_urgent_call_table j hj).kept (Kept.of_eq (WroteIn.kept (rs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) (by wrote_since hc) (Apart.row h.apart_settled_table (by omega))) (by bv_omega)) (by tidy) rfl
                 · first
                   | ((try clear hgiven_2); (first | (tidy; done) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE given_2")
                   | ((first
                       | (tidy; done)
                       | (tidy; exact h.given_2)
                       | (tidy; simp only [Slice.len_val]; exact h.given_2)
                       | (tidy; simp only [Slice.len_val]; done)
                       | exact Steps.of_eq h.given_2 (by tidy) (by tidy) rfl); trace "BOUND given_2")
                 · intro j hj
                   exact (h.most_urgent_call_row j hj).kept (Kept.of_eq (WroteIn.kept (rs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) (by wrote_since hc) (Apart.row h.apart_settled_table (by omega))) (by bv_omega)) (by tidy) rfl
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
                 · tidy
                 · tidy
                 · tidy
                 · tidy
                 · tidy
                 · tidy
                 · tidy)
              | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
          refine returns_after link3 fun w3 hl3 => ?_
          obtain ⟨hb3, hcw3, hf3_0, hf3_1, hf3_2, hf3_3, hf3_4, hf3_5, hf3_6, hf3_7, hf3_8, hf3_9, hf3_10, hf3_11, hf3_12, hf3_13, hf3_14, hf3_15, hf3_16⟩ := hl3
          refine returns_then (Most_urgent_call.called tasks none w3 hb3) fun o u3 hq3 => ?_
          obtain ⟨hpc3, hw3, hv3⟩ := hq3
          try obtain ⟨hv3, ht3⟩ := hv3
          have hc3 : WroteIn [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5] (s.get 2#5 + 4294967264#32) 32 s u3 := WroteIn.then (zs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) hcw3 (hw3.inside _ _) (by decide) (by decide)
          have hload3 : Loaded u3.mem entry code := hw3.1 ▸ hb3.loaded
          have hk3_0 : u3.get 2#5 = s.get 2#5 + 4294967264#32 := (hw3.get (by decide)).trans hf3_0
          have hk3_1 : u3.word (s.get 2#5 + 4294967292#32) = s.get 1#5 := (hw3.word _).trans hf3_1
          have hk3_2 : u3.word (s.get 2#5 + 4294967288#32) = s.get 8#5 := (hw3.word _).trans hf3_2
          have hk3_3 : u3.word (s.get 2#5 + 4294967284#32) = s.get 9#5 := (hw3.word _).trans hf3_3
          have hk3_4 : u3.word (s.get 2#5 + 4294967280#32) = s.get 18#5 := (hw3.word _).trans hf3_4
          have hk3_5 : u3.word (s.get 2#5 + 4294967276#32) = s.get 19#5 := (hw3.word _).trans hf3_5
          have hk3_6 : u3.word (s.get 2#5 + 4294967272#32) = s.get 20#5 := (hw3.word _).trans hf3_6
          have hk3_7 : u3.word (s.get 2#5 + 4294967268#32) = s.get 21#5 := (hw3.word _).trans hf3_7
          have hk3_12 : u3.get 13#5 = s.get 13#5 := (hw3.get (by decide)).trans hf3_12
          rcases o with _ | next
          · try simp only [MC.Find.SelftestUrgent.Most_urgent.Kept] at hv3
            try dsimp only
            refine Gen.Returns.ok_iff.mpr ?_
            walk_out
            all_goals (
              subst_vars
              first
              | (refine Leads.here (show Back s false _ from ⟨by tidy, by wrote_all hc3, ?_⟩)
                 first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (tidy; exact hv3) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rw [ht2]; exact hv2) | (tidy; rw [ht3]; exact hv3) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
              | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
          · try simp only [MC.Find.SelftestUrgent.Most_urgent.Kept] at hv3
            try obtain ⟨hv3, ht3, hn3⟩ := hv3
            try dsimp only
            refine Gen.Returns.ok_iff.mpr ?_
            walk_out
            all_goals (
              subst_vars
              first
              | (refine Leads.here (show Back s (tid = next) _ from ⟨by tidy, by wrote_all hc3, ?_⟩)
                 first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (tidy; exact hv3) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rw [ht2]; exact hv2) | (tidy; rw [ht3]; exact hv3) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
              | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
      · skip
        have link2 : Leads s fun w2 =>
            (Attentive.Before tasks w2 ∧ WroteIn [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5] (s.get 2#5 + 4294967264#32) 32 s w2 ∧ w2.get 2#5 = s.get 2#5 + 4294967264#32 ∧ w2.word (s.get 2#5 + 4294967292#32) = s.get 1#5 ∧ w2.word (s.get 2#5 + 4294967288#32) = s.get 8#5 ∧ w2.word (s.get 2#5 + 4294967284#32) = s.get 9#5 ∧ w2.word (s.get 2#5 + 4294967280#32) = s.get 18#5 ∧ w2.word (s.get 2#5 + 4294967276#32) = s.get 19#5 ∧ w2.word (s.get 2#5 + 4294967272#32) = s.get 20#5 ∧ w2.word (s.get 2#5 + 4294967268#32) = s.get 21#5 ∧ w2.get 1#5 = s.get 1#5 ∧ w2.get 10#5 = s.get 10#5 ∧ w2.get 11#5 = s.get 11#5 ∧ w2.get 12#5 = s.get 12#5 ∧ w2.get 13#5 = s.get 13#5 ∧ w2.get 14#5 = s.get 14#5 ∧ w2.get 15#5 = s.get 15#5 ∧ w2.get 16#5 = s.get 16#5 ∧ w2.get 17#5 = s.get 17#5) := by
          walk_all 0x80008128#32
          all_goals (
            subst_vars
            first
            | (refine Leads.here ⟨⟨by is_loaded, by tidy, ?_, ?_, ?_⟩, by wrote_since hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
               · first
                 | ((try clear hattentive_rest); (first | (tidy; done) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE attentive_rest")
                 | ((first
                     | (tidy; done)
                     | (tidy; exact h.attentive_rest)
                     | (tidy; simp only [Slice.len_val]; exact h.attentive_rest)
                     | (tidy; simp only [Slice.len_val]; done)
                     | exact Steps.of_eq h.attentive_rest (by tidy) (by tidy) rfl); trace "BOUND attentive_rest")
               · (have := hz2; omega)
               · intro j hj
                 exact (h.attentive_table j hj).kept (Kept.of_eq (WroteIn.kept (rs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) (by wrote_since hc) (Apart.row h.apart_settled_table (by omega))) (by bv_omega)) (by tidy) rfl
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
               · tidy
               · tidy
               · tidy
               · tidy
               · tidy
               · tidy
               · tidy)
            | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
        refine returns_after link2 fun w2 hl2 => ?_
        obtain ⟨hb2, hcw2, hf2_0, hf2_1, hf2_2, hf2_3, hf2_4, hf2_5, hf2_6, hf2_7, hf2_8, hf2_9, hf2_10, hf2_11, hf2_12, hf2_13, hf2_14, hf2_15, hf2_16⟩ := hl2
        refine returns_then (Attentive.called tasks w2 hb2) fun b2 u2 hq2 => ?_
        obtain ⟨hpc2, hw2, hv2⟩ := hq2
        try obtain ⟨hv2, ht2⟩ := hv2
        have hc2 : WroteIn [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5] (s.get 2#5 + 4294967264#32) 32 s u2 := WroteIn.then (zs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) hcw2 (hw2.inside _ _) (by decide) (by decide)
        have hload2 : Loaded u2.mem entry code := hw2.1 ▸ hb2.loaded
        have hk2_0 : u2.get 2#5 = s.get 2#5 + 4294967264#32 := (hw2.get (by decide)).trans hf2_0
        have hk2_1 : u2.word (s.get 2#5 + 4294967292#32) = s.get 1#5 := (hw2.word _).trans hf2_1
        have hk2_2 : u2.word (s.get 2#5 + 4294967288#32) = s.get 8#5 := (hw2.word _).trans hf2_2
        have hk2_3 : u2.word (s.get 2#5 + 4294967284#32) = s.get 9#5 := (hw2.word _).trans hf2_3
        have hk2_4 : u2.word (s.get 2#5 + 4294967280#32) = s.get 18#5 := (hw2.word _).trans hf2_4
        have hk2_5 : u2.word (s.get 2#5 + 4294967276#32) = s.get 19#5 := (hw2.word _).trans hf2_5
        have hk2_6 : u2.word (s.get 2#5 + 4294967272#32) = s.get 20#5 := (hw2.word _).trans hf2_6
        have hk2_7 : u2.word (s.get 2#5 + 4294967268#32) = s.get 21#5 := (hw2.word _).trans hf2_7
        have hk2_8 : u2.get 1#5 = s.get 1#5 := (hw2.get (by decide)).trans hf2_8
        have hk2_9 : u2.get 10#5 = s.get 10#5 := (hw2.get (by decide)).trans hf2_9
        have hk2_10 : u2.get 11#5 = s.get 11#5 := (hw2.get (by decide)).trans hf2_10
        have hk2_15 : u2.get 16#5 = s.get 16#5 := (hw2.get (by decide)).trans hf2_15
        have hk2_16 : u2.get 17#5 = s.get 17#5 := (hw2.get (by decide)).trans hf2_16
        cases b2
        · try simp only [Bool.false_eq_true, ↓reduceIte] at hv2 ⊢
          refine Gen.Returns.ok_iff.mpr ?_
          walk_out
          all_goals (
            subst_vars
            first
            | (refine Leads.here (show Back s false _ from ⟨by tidy, by wrote_all hc2, ?_⟩)
               first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rw [ht2]; exact hv2) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
            | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
        · try simp only [↓reduceIte] at hv2 ⊢
          by_cases hz3 : tasks.val.length = 0
          · rw [most_urgent_empty tasks none hz3]
            refine Gen.Returns.bind (p := fun r => r = none) (Gen.Returns.ok_iff.mpr rfl) fun r hr => ?_
            subst hr
            try simp only []
            try dsimp only
            refine Gen.Returns.ok_iff.mpr ?_
            walk_out
            all_goals (
              subst_vars
              first
              | (refine Leads.here (show Back s false _ from ⟨by tidy, by wrote_all hc2, ?_⟩)
                 first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rw [ht2]; exact hv2) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
              | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
          · skip
            have link3 : Leads u2 fun w3 =>
                (Most_urgent_call.Before tasks none w3 ∧ WroteIn [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5] (s.get 2#5 + 4294967264#32) 32 s w3 ∧ w3.get 2#5 = s.get 2#5 + 4294967264#32 ∧ w3.word (s.get 2#5 + 4294967292#32) = s.get 1#5 ∧ w3.word (s.get 2#5 + 4294967288#32) = s.get 8#5 ∧ w3.word (s.get 2#5 + 4294967284#32) = s.get 9#5 ∧ w3.word (s.get 2#5 + 4294967280#32) = s.get 18#5 ∧ w3.word (s.get 2#5 + 4294967276#32) = s.get 19#5 ∧ w3.word (s.get 2#5 + 4294967272#32) = s.get 20#5 ∧ w3.word (s.get 2#5 + 4294967268#32) = s.get 21#5 ∧ w3.get 1#5 = s.get 1#5 ∧ w3.get 10#5 = s.get 10#5 ∧ w3.get 11#5 = s.get 11#5 ∧ w3.get 16#5 = s.get 16#5 ∧ w3.get 17#5 = s.get 17#5) := by
              walk_all 0x80008162#32
              all_goals (
                subst_vars
                first
                | (refine Leads.here ⟨⟨by is_loaded, by tidy, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wrote_since hc2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                   · exact Loaded.wrote_in h.most_urgent_call_callee (by wrote_since hc2) h.apart_most_urgent_call_callee
                   · first
                     | ((try clear hmost_urgent_call_r0); (first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE most_urgent_call_r0")
                     | ((first
                         | (tidy; done)
                         | (tidy; exact h.most_urgent_call_r0)
                         | (tidy; simp only [Slice.len_val]; exact h.most_urgent_call_r0)
                         | (tidy; simp only [Slice.len_val]; done)
                         | exact Steps.of_eq h.most_urgent_call_r0 (by tidy) (by tidy) rfl); trace "BOUND most_urgent_call_r0")
                   · first
                     | ((try clear hgiven_2); (first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE given_2")
                     | ((first
                         | (tidy; done)
                         | (tidy; exact h.given_2)
                         | (tidy; simp only [Slice.len_val]; exact h.given_2)
                         | (tidy; simp only [Slice.len_val]; done)
                         | exact Steps.of_eq h.given_2 (by tidy) (by tidy) rfl); trace "BOUND given_2")
                   · intro j hj
                     exact (h.most_urgent_call_table j hj).kept (Kept.of_eq (WroteIn.kept (rs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) (by wrote_since hc2) (Apart.row h.apart_settled_table (by omega))) (by bv_omega)) (by tidy) rfl
                   · first
                     | ((try clear hgiven_2); (first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE given_2")
                     | ((first
                         | (tidy; done)
                         | (tidy; exact h.given_2)
                         | (tidy; simp only [Slice.len_val]; exact h.given_2)
                         | (tidy; simp only [Slice.len_val]; done)
                         | exact Steps.of_eq h.given_2 (by tidy) (by tidy) rfl); trace "BOUND given_2")
                   · intro j hj
                     exact (h.most_urgent_call_row j hj).kept (Kept.of_eq (WroteIn.kept (rs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) (by wrote_since hc2) (Apart.row h.apart_settled_table (by omega))) (by bv_omega)) (by tidy) rfl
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
                   · tidy
                   · tidy
                   · tidy)
                | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
            refine returns_after link3 fun w3 hl3 => ?_
            obtain ⟨hb3, hcw3, hf3_0, hf3_1, hf3_2, hf3_3, hf3_4, hf3_5, hf3_6, hf3_7, hf3_8, hf3_9, hf3_10, hf3_11, hf3_12⟩ := hl3
            refine returns_then (Most_urgent_call.called tasks none w3 hb3) fun o u3 hq3 => ?_
            obtain ⟨hpc3, hw3, hv3⟩ := hq3
            try obtain ⟨hv3, ht3⟩ := hv3
            have hc3 : WroteIn [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5] (s.get 2#5 + 4294967264#32) 32 s u3 := WroteIn.then (zs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) hcw3 (hw3.inside _ _) (by decide) (by decide)
            have hload3 : Loaded u3.mem entry code := hw3.1 ▸ hb3.loaded
            have hk3_0 : u3.get 2#5 = s.get 2#5 + 4294967264#32 := (hw3.get (by decide)).trans hf3_0
            have hk3_1 : u3.word (s.get 2#5 + 4294967292#32) = s.get 1#5 := (hw3.word _).trans hf3_1
            have hk3_2 : u3.word (s.get 2#5 + 4294967288#32) = s.get 8#5 := (hw3.word _).trans hf3_2
            have hk3_3 : u3.word (s.get 2#5 + 4294967284#32) = s.get 9#5 := (hw3.word _).trans hf3_3
            have hk3_4 : u3.word (s.get 2#5 + 4294967280#32) = s.get 18#5 := (hw3.word _).trans hf3_4
            have hk3_5 : u3.word (s.get 2#5 + 4294967276#32) = s.get 19#5 := (hw3.word _).trans hf3_5
            have hk3_6 : u3.word (s.get 2#5 + 4294967272#32) = s.get 20#5 := (hw3.word _).trans hf3_6
            have hk3_7 : u3.word (s.get 2#5 + 4294967268#32) = s.get 21#5 := (hw3.word _).trans hf3_7
            rcases o with _ | next
            · try simp only [MC.Find.SelftestUrgent.Most_urgent.Kept] at hv3
              try dsimp only
              refine Gen.Returns.ok_iff.mpr ?_
              walk_out
              all_goals (
                subst_vars
                first
                | (refine Leads.here (show Back s false _ from ⟨by tidy, by wrote_all hc3, ?_⟩)
                   first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (tidy; exact hv3) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rw [ht2]; exact hv2) | (tidy; rw [ht3]; exact hv3) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
                | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
            · try simp only [MC.Find.SelftestUrgent.Most_urgent.Kept] at hv3
              try obtain ⟨hv3, ht3, hn3⟩ := hv3
              try dsimp only
              refine Gen.Returns.ok_iff.mpr ?_
              walk_out
              all_goals (
                subst_vars
                first
                | (refine Leads.here (show Back s (tid = next) _ from ⟨by tidy, by wrote_all hc3, ?_⟩)
                   first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (tidy; exact hv3) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rw [ht2]; exact hv2) | (tidy; rw [ht3]; exact hv3) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
                | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
    · skip
      have link1 : Leads s fun w1 =>
          (Waits_permitted.Before tasks channels w1 ∧ WroteIn [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5] (s.get 2#5 + 4294967264#32) 32 s w1 ∧ w1.get 2#5 = s.get 2#5 + 4294967264#32 ∧ w1.word (s.get 2#5 + 4294967292#32) = s.get 1#5 ∧ w1.word (s.get 2#5 + 4294967288#32) = s.get 8#5 ∧ w1.word (s.get 2#5 + 4294967284#32) = s.get 9#5 ∧ w1.word (s.get 2#5 + 4294967280#32) = s.get 18#5 ∧ w1.word (s.get 2#5 + 4294967276#32) = s.get 19#5 ∧ w1.word (s.get 2#5 + 4294967272#32) = s.get 20#5 ∧ w1.word (s.get 2#5 + 4294967268#32) = s.get 21#5 ∧ w1.get 1#5 = s.get 1#5 ∧ w1.get 10#5 = s.get 10#5 ∧ w1.get 11#5 = s.get 11#5 ∧ w1.get 12#5 = s.get 12#5 ∧ w1.get 13#5 = s.get 13#5 ∧ w1.get 14#5 = s.get 14#5 ∧ w1.get 15#5 = s.get 15#5 ∧ w1.get 16#5 = s.get 16#5 ∧ w1.get 17#5 = s.get 17#5) := by
        walk_all 0x800080c6#32
        all_goals (
          subst_vars
          first
          | (refine Leads.here ⟨⟨by is_loaded, by tidy, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wrote_since hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
             · first
               | ((try clear hgiven_2); (first | (tidy; done) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE given_2")
               | ((first
                   | (tidy; done)
                   | (tidy; exact h.given_2)
                   | (tidy; simp only [Slice.len_val]; exact h.given_2)
                   | (tidy; simp only [Slice.len_val]; done)
                   | exact Steps.of_eq h.given_2 (by tidy) (by tidy) rfl); trace "BOUND given_2")
             · (have := hz1; omega)
             · intro j hj
               exact (h.waits_permitted_table j hj).kept (Kept.of_eq (WroteIn.kept (rs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) (by wrote_since hc) (Apart.row h.apart_settled_table (by omega))) (by bv_omega)) (by tidy) rfl
             · first
               | ((try clear hwaits_permitted_inner_more); (first | (tidy; done) | (have := h.settled_r0; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE waits_permitted_inner_more")
               | ((first
                   | (tidy; done)
                   | (tidy; exact h.waits_permitted_inner_more)
                   | (tidy; simp only [Slice.len_val]; exact h.waits_permitted_inner_more)
                   | (tidy; simp only [Slice.len_val]; done)
                   | exact Steps.of_eq h.waits_permitted_inner_more (by tidy) (by tidy) rfl); trace "BOUND waits_permitted_inner_more")
             · first
               | ((try clear hwaits_permitted_inner_rest); (first | (tidy; done) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE waits_permitted_inner_rest")
               | ((first
                   | (tidy; done)
                   | (tidy; exact h.waits_permitted_inner_rest)
                   | (tidy; simp only [Slice.len_val]; exact h.waits_permitted_inner_rest)
                   | (tidy; simp only [Slice.len_val]; done)
                   | exact Steps.of_eq h.waits_permitted_inner_rest (by tidy) (by tidy) rfl); trace "BOUND waits_permitted_inner_rest")
             · intro j hj
               exact (h.waits_permitted_inner_table j hj).kept (Kept.of_eq (WroteIn.kept (rs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) (by wrote_since hc) (Apart.row h.apart_waits_permitted_inner_table (by omega))) (by bv_omega)) (by tidy) rfl
             · first
               | ((try clear hwaits_permitted_guard0); (first | (tidy; done) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE waits_permitted_guard0")
               | ((first
                   | (tidy; done)
                   | (tidy; exact h.waits_permitted_guard0)
                   | (tidy; simp only [Slice.len_val]; exact h.waits_permitted_guard0)
                   | (tidy; simp only [Slice.len_val]; done)
                   | exact Steps.of_eq h.waits_permitted_guard0 (by tidy) (by tidy) rfl); trace "BOUND waits_permitted_guard0")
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
             · tidy
             · tidy
             · tidy
             · tidy
             · tidy
             · tidy
             · tidy)
          | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
      refine returns_after link1 fun w1 hl1 => ?_
      obtain ⟨hb1, hcw1, hf1_0, hf1_1, hf1_2, hf1_3, hf1_4, hf1_5, hf1_6, hf1_7, hf1_8, hf1_9, hf1_10, hf1_11, hf1_12, hf1_13, hf1_14, hf1_15, hf1_16⟩ := hl1
      refine returns_then (Waits_permitted.called tasks channels w1 hb1) fun b1 u1 hq1 => ?_
      obtain ⟨hpc1, hw1, hv1⟩ := hq1
      try obtain ⟨hv1, ht1⟩ := hv1
      have hc1 : WroteIn [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5] (s.get 2#5 + 4294967264#32) 32 s u1 := WroteIn.then (zs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) hcw1 (hw1.inside _ _) (by decide) (by decide)
      have hload1 : Loaded u1.mem entry code := hw1.1 ▸ hb1.loaded
      have hk1_0 : u1.get 2#5 = s.get 2#5 + 4294967264#32 := (hw1.get (by decide)).trans hf1_0
      have hk1_1 : u1.word (s.get 2#5 + 4294967292#32) = s.get 1#5 := (hw1.word _).trans hf1_1
      have hk1_2 : u1.word (s.get 2#5 + 4294967288#32) = s.get 8#5 := (hw1.word _).trans hf1_2
      have hk1_3 : u1.word (s.get 2#5 + 4294967284#32) = s.get 9#5 := (hw1.word _).trans hf1_3
      have hk1_4 : u1.word (s.get 2#5 + 4294967280#32) = s.get 18#5 := (hw1.word _).trans hf1_4
      have hk1_5 : u1.word (s.get 2#5 + 4294967276#32) = s.get 19#5 := (hw1.word _).trans hf1_5
      have hk1_6 : u1.word (s.get 2#5 + 4294967272#32) = s.get 20#5 := (hw1.word _).trans hf1_6
      have hk1_7 : u1.word (s.get 2#5 + 4294967268#32) = s.get 21#5 := (hw1.word _).trans hf1_7
      have hk1_8 : u1.get 1#5 = s.get 1#5 := (hw1.get (by decide)).trans hf1_8
      have hk1_9 : u1.get 10#5 = s.get 10#5 := (hw1.get (by decide)).trans hf1_9
      have hk1_10 : u1.get 11#5 = s.get 11#5 := (hw1.get (by decide)).trans hf1_10
      have hk1_12 : u1.get 13#5 = s.get 13#5 := (hw1.get (by decide)).trans hf1_12
      cases b1
      · try simp only [Bool.false_eq_true, ↓reduceIte] at hv1 ⊢
        refine Gen.Returns.ok_iff.mpr ?_
        walk_out
        all_goals (
          subst_vars
          first
          | (refine Leads.here (show Back s false _ from ⟨by tidy, by wrote_all hc1, ?_⟩)
             first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
          | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
      · try simp only [↓reduceIte] at hv1 ⊢
        by_cases hz2 : tasks.val.length = 0
        · rw [attentive_empty tasks hz2]
          refine Gen.Returns.bind (p := fun r => r = true) (Gen.Returns.ok_iff.mpr rfl) fun r hr => ?_
          subst hr
          try simp only []
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hz3 : tasks.val.length = 0
          · rw [most_urgent_empty tasks none hz3]
            refine Gen.Returns.bind (p := fun r => r = none) (Gen.Returns.ok_iff.mpr rfl) fun r hr => ?_
            subst hr
            try simp only []
            try dsimp only
            refine Gen.Returns.ok_iff.mpr ?_
            walk_out
            all_goals (
              subst_vars
              first
              | (refine Leads.here (show Back s false _ from ⟨by tidy, by wrote_all hc1, ?_⟩)
                 first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
              | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
          · skip
            have link3 : Leads u1 fun w3 =>
                (Most_urgent_call.Before tasks none w3 ∧ WroteIn [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5] (s.get 2#5 + 4294967264#32) 32 s w3 ∧ w3.get 2#5 = s.get 2#5 + 4294967264#32 ∧ w3.word (s.get 2#5 + 4294967292#32) = s.get 1#5 ∧ w3.word (s.get 2#5 + 4294967288#32) = s.get 8#5 ∧ w3.word (s.get 2#5 + 4294967284#32) = s.get 9#5 ∧ w3.word (s.get 2#5 + 4294967280#32) = s.get 18#5 ∧ w3.word (s.get 2#5 + 4294967276#32) = s.get 19#5 ∧ w3.word (s.get 2#5 + 4294967272#32) = s.get 20#5 ∧ w3.word (s.get 2#5 + 4294967268#32) = s.get 21#5 ∧ w3.get 1#5 = s.get 1#5 ∧ w3.get 10#5 = s.get 10#5 ∧ w3.get 11#5 = s.get 11#5 ∧ w3.get 13#5 = s.get 13#5) := by
              walk_all 0x80008162#32
              all_goals (
                subst_vars
                first
                | (refine Leads.here ⟨⟨by is_loaded, by tidy, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wrote_since hc1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                   · exact Loaded.wrote_in h.most_urgent_call_callee (by wrote_since hc1) h.apart_most_urgent_call_callee
                   · first
                     | ((try clear hmost_urgent_call_r0); (first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE most_urgent_call_r0")
                     | ((first
                         | (tidy; done)
                         | (tidy; exact h.most_urgent_call_r0)
                         | (tidy; simp only [Slice.len_val]; exact h.most_urgent_call_r0)
                         | (tidy; simp only [Slice.len_val]; done)
                         | exact Steps.of_eq h.most_urgent_call_r0 (by tidy) (by tidy) rfl); trace "BOUND most_urgent_call_r0")
                   · first
                     | ((try clear hgiven_2); (first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE given_2")
                     | ((first
                         | (tidy; done)
                         | (tidy; exact h.given_2)
                         | (tidy; simp only [Slice.len_val]; exact h.given_2)
                         | (tidy; simp only [Slice.len_val]; done)
                         | exact Steps.of_eq h.given_2 (by tidy) (by tidy) rfl); trace "BOUND given_2")
                   · intro j hj
                     exact (h.most_urgent_call_table j hj).kept (Kept.of_eq (WroteIn.kept (rs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) (by wrote_since hc1) (Apart.row h.apart_settled_table (by omega))) (by bv_omega)) (by tidy) rfl
                   · first
                     | ((try clear hgiven_2); (first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE given_2")
                     | ((first
                         | (tidy; done)
                         | (tidy; exact h.given_2)
                         | (tidy; simp only [Slice.len_val]; exact h.given_2)
                         | (tidy; simp only [Slice.len_val]; done)
                         | exact Steps.of_eq h.given_2 (by tidy) (by tidy) rfl); trace "BOUND given_2")
                   · intro j hj
                     exact (h.most_urgent_call_row j hj).kept (Kept.of_eq (WroteIn.kept (rs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) (by wrote_since hc1) (Apart.row h.apart_settled_table (by omega))) (by bv_omega)) (by tidy) rfl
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
                   · tidy
                   · tidy)
                | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
            refine returns_after link3 fun w3 hl3 => ?_
            obtain ⟨hb3, hcw3, hf3_0, hf3_1, hf3_2, hf3_3, hf3_4, hf3_5, hf3_6, hf3_7, hf3_8, hf3_9, hf3_10, hf3_11⟩ := hl3
            refine returns_then (Most_urgent_call.called tasks none w3 hb3) fun o u3 hq3 => ?_
            obtain ⟨hpc3, hw3, hv3⟩ := hq3
            try obtain ⟨hv3, ht3⟩ := hv3
            have hc3 : WroteIn [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5] (s.get 2#5 + 4294967264#32) 32 s u3 := WroteIn.then (zs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) hcw3 (hw3.inside _ _) (by decide) (by decide)
            have hload3 : Loaded u3.mem entry code := hw3.1 ▸ hb3.loaded
            have hk3_0 : u3.get 2#5 = s.get 2#5 + 4294967264#32 := (hw3.get (by decide)).trans hf3_0
            have hk3_1 : u3.word (s.get 2#5 + 4294967292#32) = s.get 1#5 := (hw3.word _).trans hf3_1
            have hk3_2 : u3.word (s.get 2#5 + 4294967288#32) = s.get 8#5 := (hw3.word _).trans hf3_2
            have hk3_3 : u3.word (s.get 2#5 + 4294967284#32) = s.get 9#5 := (hw3.word _).trans hf3_3
            have hk3_4 : u3.word (s.get 2#5 + 4294967280#32) = s.get 18#5 := (hw3.word _).trans hf3_4
            have hk3_5 : u3.word (s.get 2#5 + 4294967276#32) = s.get 19#5 := (hw3.word _).trans hf3_5
            have hk3_6 : u3.word (s.get 2#5 + 4294967272#32) = s.get 20#5 := (hw3.word _).trans hf3_6
            have hk3_7 : u3.word (s.get 2#5 + 4294967268#32) = s.get 21#5 := (hw3.word _).trans hf3_7
            have hk3_11 : u3.get 13#5 = s.get 13#5 := (hw3.get (by decide)).trans hf3_11
            rcases o with _ | next
            · try simp only [MC.Find.SelftestUrgent.Most_urgent.Kept] at hv3
              try dsimp only
              refine Gen.Returns.ok_iff.mpr ?_
              walk_out
              all_goals (
                subst_vars
                first
                | (refine Leads.here (show Back s false _ from ⟨by tidy, by wrote_all hc3, ?_⟩)
                   first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (tidy; exact hv3) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rw [ht2]; exact hv2) | (tidy; rw [ht3]; exact hv3) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
                | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
            · try simp only [MC.Find.SelftestUrgent.Most_urgent.Kept] at hv3
              try obtain ⟨hv3, ht3, hn3⟩ := hv3
              try dsimp only
              refine Gen.Returns.ok_iff.mpr ?_
              walk_out
              all_goals (
                subst_vars
                first
                | (refine Leads.here (show Back s (tid = next) _ from ⟨by tidy, by wrote_all hc3, ?_⟩)
                   first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (tidy; exact hv3) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rw [ht2]; exact hv2) | (tidy; rw [ht3]; exact hv3) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
                | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
        · skip
          have link2 : Leads u1 fun w2 =>
              (Attentive.Before tasks w2 ∧ WroteIn [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5] (s.get 2#5 + 4294967264#32) 32 s w2 ∧ w2.get 2#5 = s.get 2#5 + 4294967264#32 ∧ w2.word (s.get 2#5 + 4294967292#32) = s.get 1#5 ∧ w2.word (s.get 2#5 + 4294967288#32) = s.get 8#5 ∧ w2.word (s.get 2#5 + 4294967284#32) = s.get 9#5 ∧ w2.word (s.get 2#5 + 4294967280#32) = s.get 18#5 ∧ w2.word (s.get 2#5 + 4294967276#32) = s.get 19#5 ∧ w2.word (s.get 2#5 + 4294967272#32) = s.get 20#5 ∧ w2.word (s.get 2#5 + 4294967268#32) = s.get 21#5 ∧ w2.get 1#5 = s.get 1#5 ∧ w2.get 10#5 = s.get 10#5 ∧ w2.get 11#5 = s.get 11#5 ∧ w2.get 13#5 = s.get 13#5) := by
            walk_all 0x80008128#32
            all_goals (
              subst_vars
              first
              | (refine Leads.here ⟨⟨by is_loaded, by tidy, ?_, ?_, ?_⟩, by wrote_since hc1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                 · first
                   | ((try clear hattentive_rest); (first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE attentive_rest")
                   | ((first
                       | (tidy; done)
                       | (tidy; exact h.attentive_rest)
                       | (tidy; simp only [Slice.len_val]; exact h.attentive_rest)
                       | (tidy; simp only [Slice.len_val]; done)
                       | exact Steps.of_eq h.attentive_rest (by tidy) (by tidy) rfl); trace "BOUND attentive_rest")
                 · (have := hz2; omega)
                 · intro j hj
                   exact (h.attentive_table j hj).kept (Kept.of_eq (WroteIn.kept (rs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) (by wrote_since hc1) (Apart.row h.apart_settled_table (by omega))) (by bv_omega)) (by tidy) rfl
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
                 · tidy
                 · tidy)
              | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
          refine returns_after link2 fun w2 hl2 => ?_
          obtain ⟨hb2, hcw2, hf2_0, hf2_1, hf2_2, hf2_3, hf2_4, hf2_5, hf2_6, hf2_7, hf2_8, hf2_9, hf2_10, hf2_11⟩ := hl2
          refine returns_then (Attentive.called tasks w2 hb2) fun b2 u2 hq2 => ?_
          obtain ⟨hpc2, hw2, hv2⟩ := hq2
          try obtain ⟨hv2, ht2⟩ := hv2
          have hc2 : WroteIn [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5] (s.get 2#5 + 4294967264#32) 32 s u2 := WroteIn.then (zs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) hcw2 (hw2.inside _ _) (by decide) (by decide)
          have hload2 : Loaded u2.mem entry code := hw2.1 ▸ hb2.loaded
          have hk2_0 : u2.get 2#5 = s.get 2#5 + 4294967264#32 := (hw2.get (by decide)).trans hf2_0
          have hk2_1 : u2.word (s.get 2#5 + 4294967292#32) = s.get 1#5 := (hw2.word _).trans hf2_1
          have hk2_2 : u2.word (s.get 2#5 + 4294967288#32) = s.get 8#5 := (hw2.word _).trans hf2_2
          have hk2_3 : u2.word (s.get 2#5 + 4294967284#32) = s.get 9#5 := (hw2.word _).trans hf2_3
          have hk2_4 : u2.word (s.get 2#5 + 4294967280#32) = s.get 18#5 := (hw2.word _).trans hf2_4
          have hk2_5 : u2.word (s.get 2#5 + 4294967276#32) = s.get 19#5 := (hw2.word _).trans hf2_5
          have hk2_6 : u2.word (s.get 2#5 + 4294967272#32) = s.get 20#5 := (hw2.word _).trans hf2_6
          have hk2_7 : u2.word (s.get 2#5 + 4294967268#32) = s.get 21#5 := (hw2.word _).trans hf2_7
          have hk2_8 : u2.get 1#5 = s.get 1#5 := (hw2.get (by decide)).trans hf2_8
          have hk2_9 : u2.get 10#5 = s.get 10#5 := (hw2.get (by decide)).trans hf2_9
          have hk2_10 : u2.get 11#5 = s.get 11#5 := (hw2.get (by decide)).trans hf2_10
          cases b2
          · try simp only [Bool.false_eq_true, ↓reduceIte] at hv2 ⊢
            refine Gen.Returns.ok_iff.mpr ?_
            walk_out
            all_goals (
              subst_vars
              first
              | (refine Leads.here (show Back s false _ from ⟨by tidy, by wrote_all hc2, ?_⟩)
                 first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rw [ht2]; exact hv2) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
              | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
          · try simp only [↓reduceIte] at hv2 ⊢
            by_cases hz3 : tasks.val.length = 0
            · rw [most_urgent_empty tasks none hz3]
              refine Gen.Returns.bind (p := fun r => r = none) (Gen.Returns.ok_iff.mpr rfl) fun r hr => ?_
              subst hr
              try simp only []
              try dsimp only
              refine Gen.Returns.ok_iff.mpr ?_
              walk_out
              all_goals (
                subst_vars
                first
                | (refine Leads.here (show Back s false _ from ⟨by tidy, by wrote_all hc2, ?_⟩)
                   first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rw [ht2]; exact hv2) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
                | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
            · skip
              have link3 : Leads u2 fun w3 =>
                  (Most_urgent_call.Before tasks none w3 ∧ WroteIn [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5] (s.get 2#5 + 4294967264#32) 32 s w3 ∧ w3.get 2#5 = s.get 2#5 + 4294967264#32 ∧ w3.word (s.get 2#5 + 4294967292#32) = s.get 1#5 ∧ w3.word (s.get 2#5 + 4294967288#32) = s.get 8#5 ∧ w3.word (s.get 2#5 + 4294967284#32) = s.get 9#5 ∧ w3.word (s.get 2#5 + 4294967280#32) = s.get 18#5 ∧ w3.word (s.get 2#5 + 4294967276#32) = s.get 19#5 ∧ w3.word (s.get 2#5 + 4294967272#32) = s.get 20#5 ∧ w3.word (s.get 2#5 + 4294967268#32) = s.get 21#5 ∧ w3.get 1#5 = s.get 1#5 ∧ w3.get 10#5 = s.get 10#5 ∧ w3.get 11#5 = s.get 11#5) := by
                walk_all 0x80008162#32
                all_goals (
                  subst_vars
                  first
                  | (refine Leads.here ⟨⟨by is_loaded, by tidy, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wrote_since hc2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                     · exact Loaded.wrote_in h.most_urgent_call_callee (by wrote_since hc2) h.apart_most_urgent_call_callee
                     · first
                       | ((try clear hmost_urgent_call_r0); (first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE most_urgent_call_r0")
                       | ((first
                           | (tidy; done)
                           | (tidy; exact h.most_urgent_call_r0)
                           | (tidy; simp only [Slice.len_val]; exact h.most_urgent_call_r0)
                           | (tidy; simp only [Slice.len_val]; done)
                           | exact Steps.of_eq h.most_urgent_call_r0 (by tidy) (by tidy) rfl); trace "BOUND most_urgent_call_r0")
                     · first
                       | ((try clear hgiven_2); (first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE given_2")
                       | ((first
                           | (tidy; done)
                           | (tidy; exact h.given_2)
                           | (tidy; simp only [Slice.len_val]; exact h.given_2)
                           | (tidy; simp only [Slice.len_val]; done)
                           | exact Steps.of_eq h.given_2 (by tidy) (by tidy) rfl); trace "BOUND given_2")
                     · intro j hj
                       exact (h.most_urgent_call_table j hj).kept (Kept.of_eq (WroteIn.kept (rs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) (by wrote_since hc2) (Apart.row h.apart_settled_table (by omega))) (by bv_omega)) (by tidy) rfl
                     · first
                       | ((try clear hgiven_2); (first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE given_2")
                       | ((first
                           | (tidy; done)
                           | (tidy; exact h.given_2)
                           | (tidy; simp only [Slice.len_val]; exact h.given_2)
                           | (tidy; simp only [Slice.len_val]; done)
                           | exact Steps.of_eq h.given_2 (by tidy) (by tidy) rfl); trace "BOUND given_2")
                     · intro j hj
                       exact (h.most_urgent_call_row j hj).kept (Kept.of_eq (WroteIn.kept (rs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) (by wrote_since hc2) (Apart.row h.apart_settled_table (by omega))) (by bv_omega)) (by tidy) rfl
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
                  | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
              refine returns_after link3 fun w3 hl3 => ?_
              obtain ⟨hb3, hcw3, hf3_0, hf3_1, hf3_2, hf3_3, hf3_4, hf3_5, hf3_6, hf3_7, hf3_8, hf3_9, hf3_10⟩ := hl3
              refine returns_then (Most_urgent_call.called tasks none w3 hb3) fun o u3 hq3 => ?_
              obtain ⟨hpc3, hw3, hv3⟩ := hq3
              try obtain ⟨hv3, ht3⟩ := hv3
              have hc3 : WroteIn [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5] (s.get 2#5 + 4294967264#32) 32 s u3 := WroteIn.then (zs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) hcw3 (hw3.inside _ _) (by decide) (by decide)
              have hload3 : Loaded u3.mem entry code := hw3.1 ▸ hb3.loaded
              have hk3_0 : u3.get 2#5 = s.get 2#5 + 4294967264#32 := (hw3.get (by decide)).trans hf3_0
              have hk3_1 : u3.word (s.get 2#5 + 4294967292#32) = s.get 1#5 := (hw3.word _).trans hf3_1
              have hk3_2 : u3.word (s.get 2#5 + 4294967288#32) = s.get 8#5 := (hw3.word _).trans hf3_2
              have hk3_3 : u3.word (s.get 2#5 + 4294967284#32) = s.get 9#5 := (hw3.word _).trans hf3_3
              have hk3_4 : u3.word (s.get 2#5 + 4294967280#32) = s.get 18#5 := (hw3.word _).trans hf3_4
              have hk3_5 : u3.word (s.get 2#5 + 4294967276#32) = s.get 19#5 := (hw3.word _).trans hf3_5
              have hk3_6 : u3.word (s.get 2#5 + 4294967272#32) = s.get 20#5 := (hw3.word _).trans hf3_6
              have hk3_7 : u3.word (s.get 2#5 + 4294967268#32) = s.get 21#5 := (hw3.word _).trans hf3_7
              rcases o with _ | next
              · try simp only [MC.Find.SelftestUrgent.Most_urgent.Kept] at hv3
                try dsimp only
                refine Gen.Returns.ok_iff.mpr ?_
                walk_out
                all_goals (
                  subst_vars
                  first
                  | (refine Leads.here (show Back s false _ from ⟨by tidy, by wrote_all hc3, ?_⟩)
                     first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (tidy; exact hv3) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rw [ht2]; exact hv2) | (tidy; rw [ht3]; exact hv3) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
                  | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
              · try simp only [MC.Find.SelftestUrgent.Most_urgent.Kept] at hv3
                try obtain ⟨hv3, ht3, hn3⟩ := hv3
                try dsimp only
                refine Gen.Returns.ok_iff.mpr ?_
                walk_out
                all_goals (
                  subst_vars
                  first
                  | (refine Leads.here (show Back s (tid = next) _ from ⟨by tidy, by wrote_all hc3, ?_⟩)
                     first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (tidy; exact hv3) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rw [ht2]; exact hv2) | (tidy; rw [ht3]; exact hv3) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
                  | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
  · skip
    have link0 : Leads s fun w0 =>
        (Settled.Before tasks last w0 ∧ WroteIn [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5] (s.get 2#5 + 4294967264#32) 32 s w0 ∧ w0.get 2#5 = s.get 2#5 + 4294967264#32 ∧ w0.word (s.get 2#5 + 4294967292#32) = s.get 1#5 ∧ w0.word (s.get 2#5 + 4294967288#32) = s.get 8#5 ∧ w0.word (s.get 2#5 + 4294967284#32) = s.get 9#5 ∧ w0.word (s.get 2#5 + 4294967280#32) = s.get 18#5 ∧ w0.word (s.get 2#5 + 4294967276#32) = s.get 19#5 ∧ w0.word (s.get 2#5 + 4294967272#32) = s.get 20#5 ∧ w0.word (s.get 2#5 + 4294967268#32) = s.get 21#5 ∧ w0.get 1#5 = s.get 1#5 ∧ w0.get 10#5 = s.get 10#5 ∧ w0.get 11#5 = s.get 11#5 ∧ w0.get 12#5 = s.get 12#5 ∧ w0.get 13#5 = s.get 13#5 ∧ w0.get 14#5 = s.get 14#5 ∧ w0.get 15#5 = s.get 15#5 ∧ w0.get 16#5 = s.get 16#5 ∧ w0.get 17#5 = s.get 17#5 ∧ w0.get 18#5 = s.get 15#5 ∧ w0.get 19#5 = s.get 14#5) := by
      walk_all 0x8000804a#32
      all_goals (
        subst_vars
        first
        | (refine Leads.here ⟨⟨by is_loaded, by tidy, ?_, ?_, ?_, ?_⟩, by wrote_since hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
           · first
             | ((try clear hsettled_r0); (first | (tidy; done) | (have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac) | (tidy; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE settled_r0")
             | ((first
                 | (tidy; done)
                 | (tidy; exact h.settled_r0)
                 | (tidy; simp only [Slice.len_val]; exact h.settled_r0)
                 | (tidy; simp only [Slice.len_val]; done)
                 | exact Steps.of_eq h.settled_r0 (by tidy) (by tidy) rfl); trace "BOUND settled_r0")
           · first
             | ((try clear hsettled_rest); (first | (tidy; done) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE settled_rest")
             | ((first
                 | (tidy; done)
                 | (tidy; exact h.settled_rest)
                 | (tidy; simp only [Slice.len_val]; exact h.settled_rest)
                 | (tidy; simp only [Slice.len_val]; done)
                 | exact Steps.of_eq h.settled_rest (by tidy) (by tidy) rfl); trace "BOUND settled_rest")
           · (have := hz0; omega)
           · intro j hj
             exact (h.settled_table j hj).kept (Kept.of_eq (WroteIn.kept (rs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) (by wrote_since hc) (Apart.row h.apart_settled_table (by omega))) (by bv_omega)) (by tidy) rfl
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
           · tidy
           · tidy
           · tidy
           · tidy
           · tidy
           · tidy
           · tidy
           · tidy
           · tidy)
        | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
    refine returns_after link0 fun w0 hl0 => ?_
    obtain ⟨hb0, hcw0, hf0_0, hf0_1, hf0_2, hf0_3, hf0_4, hf0_5, hf0_6, hf0_7, hf0_8, hf0_9, hf0_10, hf0_11, hf0_12, hf0_13, hf0_14, hf0_15, hf0_16, hf0_17, hf0_18⟩ := hl0
    refine returns_then (Settled.leaves tasks last w0 hb0) fun b u0 hq0 => ?_
    obtain ⟨⟨hpc0, hw0, hv0⟩, hl0_0, hl0_1, hl0_2, hl0_3⟩ := hq0
    have hL0_5 : u0.get 5#5 = ((s.get 11#5 <<< 4) + (s.get 11#5 <<< 6)) := by
      rw [hl0_0]; first | rfl | (simp only [hf0_0, hf0_1, hf0_2, hf0_3, hf0_4, hf0_5, hf0_6, hf0_7, hf0_8, hf0_9, hf0_10, hf0_11, hf0_12, hf0_13, hf0_14, hf0_15, hf0_16, hf0_17, hf0_18]; done) | (tidy; done)
    try obtain ⟨hv0, ht0⟩ := hv0
    have hc0 : WroteIn [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5] (s.get 2#5 + 4294967264#32) 32 s u0 := WroteIn.then (zs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) hcw0 (hw0.inside _ _) (by decide) (by decide)
    have hload0 : Loaded u0.mem entry code := hw0.1 ▸ hb0.loaded
    have hk0_0 : u0.get 2#5 = s.get 2#5 + 4294967264#32 := (hw0.get (by decide)).trans hf0_0
    have hk0_1 : u0.word (s.get 2#5 + 4294967292#32) = s.get 1#5 := (hw0.word _).trans hf0_1
    have hk0_2 : u0.word (s.get 2#5 + 4294967288#32) = s.get 8#5 := (hw0.word _).trans hf0_2
    have hk0_3 : u0.word (s.get 2#5 + 4294967284#32) = s.get 9#5 := (hw0.word _).trans hf0_3
    have hk0_4 : u0.word (s.get 2#5 + 4294967280#32) = s.get 18#5 := (hw0.word _).trans hf0_4
    have hk0_5 : u0.word (s.get 2#5 + 4294967276#32) = s.get 19#5 := (hw0.word _).trans hf0_5
    have hk0_6 : u0.word (s.get 2#5 + 4294967272#32) = s.get 20#5 := (hw0.word _).trans hf0_6
    have hk0_7 : u0.word (s.get 2#5 + 4294967268#32) = s.get 21#5 := (hw0.word _).trans hf0_7
    have hk0_8 : u0.get 1#5 = s.get 1#5 := (hw0.get (by decide)).trans hf0_8
    have hk0_9 : u0.get 10#5 = s.get 10#5 := (hw0.get (by decide)).trans hf0_9
    have hk0_10 : u0.get 11#5 = s.get 11#5 := (hw0.get (by decide)).trans hf0_10
    have hk0_11 : u0.get 12#5 = s.get 12#5 := (hw0.get (by decide)).trans hf0_11
    have hk0_12 : u0.get 13#5 = s.get 13#5 := (hw0.get (by decide)).trans hf0_12
    have hk0_15 : u0.get 16#5 = s.get 16#5 := (hw0.get (by decide)).trans hf0_15
    have hk0_16 : u0.get 17#5 = s.get 17#5 := (hw0.get (by decide)).trans hf0_16
    have hk0_17 : u0.get 18#5 = s.get 15#5 := (hw0.get (by decide)).trans hf0_17
    have hk0_18 : u0.get 19#5 = s.get 14#5 := (hw0.get (by decide)).trans hf0_18
    cases b
    · try simp only [Bool.false_eq_true, ↓reduceIte] at hv0 ⊢
      refine Gen.Returns.ok_iff.mpr ?_
      walk_out
      all_goals (
        subst_vars
        first
        | (refine Leads.here (show Back s false _ from ⟨by tidy, by wrote_all hc0, ?_⟩)
           first | (tidy; done) | (tidy; exact hv0) | (tidy; rw [ht0]; exact hv0) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
        | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
    · try simp only [↓reduceIte] at hv0 ⊢
      by_cases hz1 : tasks.val.length = 0
      · rw [waits_permitted_empty tasks channels hz1]
        refine Gen.Returns.bind (p := fun r => r = true) (Gen.Returns.ok_iff.mpr rfl) fun r hr => ?_
        subst hr
        try simp only []
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hz2 : tasks.val.length = 0
        · rw [attentive_empty tasks hz2]
          refine Gen.Returns.bind (p := fun r => r = true) (Gen.Returns.ok_iff.mpr rfl) fun r hr => ?_
          subst hr
          try simp only []
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hz3 : tasks.val.length = 0
          · rw [most_urgent_empty tasks none hz3]
            refine Gen.Returns.bind (p := fun r => r = none) (Gen.Returns.ok_iff.mpr rfl) fun r hr => ?_
            subst hr
            try simp only []
            try dsimp only
            refine Gen.Returns.ok_iff.mpr ?_
            walk_out
            all_goals (
              subst_vars
              first
              | (refine Leads.here (show Back s false _ from ⟨by tidy, by wrote_all hc0, ?_⟩)
                 first | (tidy; done) | (tidy; exact hv0) | (tidy; rw [ht0]; exact hv0) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
              | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
          · skip
            have link3 : Leads u0 fun w3 =>
                (Most_urgent_call.Before tasks none w3 ∧ WroteIn [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5] (s.get 2#5 + 4294967264#32) 32 s w3 ∧ w3.get 2#5 = s.get 2#5 + 4294967264#32 ∧ w3.word (s.get 2#5 + 4294967292#32) = s.get 1#5 ∧ w3.word (s.get 2#5 + 4294967288#32) = s.get 8#5 ∧ w3.word (s.get 2#5 + 4294967284#32) = s.get 9#5 ∧ w3.word (s.get 2#5 + 4294967280#32) = s.get 18#5 ∧ w3.word (s.get 2#5 + 4294967276#32) = s.get 19#5 ∧ w3.word (s.get 2#5 + 4294967272#32) = s.get 20#5 ∧ w3.word (s.get 2#5 + 4294967268#32) = s.get 21#5 ∧ w3.get 1#5 = s.get 1#5 ∧ w3.get 10#5 = s.get 10#5 ∧ w3.get 11#5 = s.get 11#5 ∧ w3.get 12#5 = s.get 12#5 ∧ w3.get 13#5 = s.get 13#5 ∧ w3.get 16#5 = s.get 16#5 ∧ w3.get 17#5 = s.get 17#5 ∧ w3.get 18#5 = s.get 15#5 ∧ w3.get 19#5 = s.get 14#5 ∧ w3.get 5#5 = ((s.get 11#5 <<< 4) + (s.get 11#5 <<< 6))) := by
              walk_all 0x80008162#32
              all_goals (
                subst_vars
                first
                | (refine Leads.here ⟨⟨by is_loaded, by tidy, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wrote_since hc0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                   · exact Loaded.wrote_in h.most_urgent_call_callee (by wrote_since hc0) h.apart_most_urgent_call_callee
                   · first
                     | ((try clear hmost_urgent_call_r0); (first | (tidy; done) | (tidy; exact hv0) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE most_urgent_call_r0")
                     | ((first
                         | (tidy; done)
                         | (tidy; exact h.most_urgent_call_r0)
                         | (tidy; simp only [Slice.len_val]; exact h.most_urgent_call_r0)
                         | (tidy; simp only [Slice.len_val]; done)
                         | exact Steps.of_eq h.most_urgent_call_r0 (by tidy) (by tidy) rfl); trace "BOUND most_urgent_call_r0")
                   · first
                     | ((try clear hgiven_2); (first | (tidy; done) | (tidy; exact hv0) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE given_2")
                     | ((first
                         | (tidy; done)
                         | (tidy; exact h.given_2)
                         | (tidy; simp only [Slice.len_val]; exact h.given_2)
                         | (tidy; simp only [Slice.len_val]; done)
                         | exact Steps.of_eq h.given_2 (by tidy) (by tidy) rfl); trace "BOUND given_2")
                   · intro j hj
                     exact (h.most_urgent_call_table j hj).kept (Kept.of_eq (WroteIn.kept (rs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) (by wrote_since hc0) (Apart.row h.apart_settled_table (by omega))) (by bv_omega)) (by tidy) rfl
                   · first
                     | ((try clear hgiven_2); (first | (tidy; done) | (tidy; exact hv0) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE given_2")
                     | ((first
                         | (tidy; done)
                         | (tidy; exact h.given_2)
                         | (tidy; simp only [Slice.len_val]; exact h.given_2)
                         | (tidy; simp only [Slice.len_val]; done)
                         | exact Steps.of_eq h.given_2 (by tidy) (by tidy) rfl); trace "BOUND given_2")
                   · intro j hj
                     exact (h.most_urgent_call_row j hj).kept (Kept.of_eq (WroteIn.kept (rs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) (by wrote_since hc0) (Apart.row h.apart_settled_table (by omega))) (by bv_omega)) (by tidy) rfl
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
                   · tidy
                   · tidy
                   · tidy
                   · tidy
                   · tidy
                   · tidy
                   · tidy
                   · tidy)
                | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
            refine returns_after link3 fun w3 hl3 => ?_
            obtain ⟨hb3, hcw3, hf3_0, hf3_1, hf3_2, hf3_3, hf3_4, hf3_5, hf3_6, hf3_7, hf3_8, hf3_9, hf3_10, hf3_11, hf3_12, hf3_13, hf3_14, hf3_15, hf3_16, hf3_17⟩ := hl3
            refine returns_then (Most_urgent_call.called tasks none w3 hb3) fun o u3 hq3 => ?_
            obtain ⟨hpc3, hw3, hv3⟩ := hq3
            try obtain ⟨hv3, ht3⟩ := hv3
            have hc3 : WroteIn [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5] (s.get 2#5 + 4294967264#32) 32 s u3 := WroteIn.then (zs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) hcw3 (hw3.inside _ _) (by decide) (by decide)
            have hload3 : Loaded u3.mem entry code := hw3.1 ▸ hb3.loaded
            have hk3_0 : u3.get 2#5 = s.get 2#5 + 4294967264#32 := (hw3.get (by decide)).trans hf3_0
            have hk3_1 : u3.word (s.get 2#5 + 4294967292#32) = s.get 1#5 := (hw3.word _).trans hf3_1
            have hk3_2 : u3.word (s.get 2#5 + 4294967288#32) = s.get 8#5 := (hw3.word _).trans hf3_2
            have hk3_3 : u3.word (s.get 2#5 + 4294967284#32) = s.get 9#5 := (hw3.word _).trans hf3_3
            have hk3_4 : u3.word (s.get 2#5 + 4294967280#32) = s.get 18#5 := (hw3.word _).trans hf3_4
            have hk3_5 : u3.word (s.get 2#5 + 4294967276#32) = s.get 19#5 := (hw3.word _).trans hf3_5
            have hk3_6 : u3.word (s.get 2#5 + 4294967272#32) = s.get 20#5 := (hw3.word _).trans hf3_6
            have hk3_7 : u3.word (s.get 2#5 + 4294967268#32) = s.get 21#5 := (hw3.word _).trans hf3_7
            have hk3_12 : u3.get 13#5 = s.get 13#5 := (hw3.get (by decide)).trans hf3_12
            have hk3_15 : u3.get 18#5 = s.get 15#5 := (hw3.get (by decide)).trans hf3_15
            have hk3_16 : u3.get 19#5 = s.get 14#5 := (hw3.get (by decide)).trans hf3_16
            rcases o with _ | next
            · try simp only [MC.Find.SelftestUrgent.Most_urgent.Kept] at hv3
              try dsimp only
              refine Gen.Returns.ok_iff.mpr ?_
              walk_out
              all_goals (
                subst_vars
                first
                | (refine Leads.here (show Back s false _ from ⟨by tidy, by wrote_all hc3, ?_⟩)
                   first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (tidy; exact hv3) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rw [ht2]; exact hv2) | (tidy; rw [ht3]; exact hv3) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
                | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
            · try simp only [MC.Find.SelftestUrgent.Most_urgent.Kept] at hv3
              try obtain ⟨hv3, ht3, hn3⟩ := hv3
              try dsimp only
              refine Gen.Returns.ok_iff.mpr ?_
              walk_out
              all_goals (
                subst_vars
                first
                | (refine Leads.here (show Back s (tid = next) _ from ⟨by tidy, by wrote_all hc3, ?_⟩)
                   first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (tidy; exact hv3) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rw [ht2]; exact hv2) | (tidy; rw [ht3]; exact hv3) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
                | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
        · skip
          have link2 : Leads u0 fun w2 =>
              (Attentive.Before tasks w2 ∧ WroteIn [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5] (s.get 2#5 + 4294967264#32) 32 s w2 ∧ w2.get 2#5 = s.get 2#5 + 4294967264#32 ∧ w2.word (s.get 2#5 + 4294967292#32) = s.get 1#5 ∧ w2.word (s.get 2#5 + 4294967288#32) = s.get 8#5 ∧ w2.word (s.get 2#5 + 4294967284#32) = s.get 9#5 ∧ w2.word (s.get 2#5 + 4294967280#32) = s.get 18#5 ∧ w2.word (s.get 2#5 + 4294967276#32) = s.get 19#5 ∧ w2.word (s.get 2#5 + 4294967272#32) = s.get 20#5 ∧ w2.word (s.get 2#5 + 4294967268#32) = s.get 21#5 ∧ w2.get 1#5 = s.get 1#5 ∧ w2.get 10#5 = s.get 10#5 ∧ w2.get 11#5 = s.get 11#5 ∧ w2.get 12#5 = s.get 12#5 ∧ w2.get 13#5 = s.get 13#5 ∧ w2.get 16#5 = s.get 16#5 ∧ w2.get 17#5 = s.get 17#5 ∧ w2.get 18#5 = s.get 15#5 ∧ w2.get 19#5 = s.get 14#5 ∧ w2.get 5#5 = ((s.get 11#5 <<< 4) + (s.get 11#5 <<< 6))) := by
            walk_all 0x80008128#32
            all_goals (
              subst_vars
              first
              | (refine Leads.here ⟨⟨by is_loaded, by tidy, ?_, ?_, ?_⟩, by wrote_since hc0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                 · first
                   | ((try clear hattentive_rest); (first | (tidy; done) | (tidy; exact hv0) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE attentive_rest")
                   | ((first
                       | (tidy; done)
                       | (tidy; exact h.attentive_rest)
                       | (tidy; simp only [Slice.len_val]; exact h.attentive_rest)
                       | (tidy; simp only [Slice.len_val]; done)
                       | exact Steps.of_eq h.attentive_rest (by tidy) (by tidy) rfl); trace "BOUND attentive_rest")
                 · (have := hz2; omega)
                 · intro j hj
                   exact (h.attentive_table j hj).kept (Kept.of_eq (WroteIn.kept (rs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) (by wrote_since hc0) (Apart.row h.apart_settled_table (by omega))) (by bv_omega)) (by tidy) rfl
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
                 · tidy
                 · tidy
                 · tidy
                 · tidy
                 · tidy
                 · tidy
                 · tidy
                 · tidy)
              | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
          refine returns_after link2 fun w2 hl2 => ?_
          obtain ⟨hb2, hcw2, hf2_0, hf2_1, hf2_2, hf2_3, hf2_4, hf2_5, hf2_6, hf2_7, hf2_8, hf2_9, hf2_10, hf2_11, hf2_12, hf2_13, hf2_14, hf2_15, hf2_16, hf2_17⟩ := hl2
          refine returns_then (Attentive.called tasks w2 hb2) fun b2 u2 hq2 => ?_
          obtain ⟨hpc2, hw2, hv2⟩ := hq2
          try obtain ⟨hv2, ht2⟩ := hv2
          have hc2 : WroteIn [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5] (s.get 2#5 + 4294967264#32) 32 s u2 := WroteIn.then (zs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) hcw2 (hw2.inside _ _) (by decide) (by decide)
          have hload2 : Loaded u2.mem entry code := hw2.1 ▸ hb2.loaded
          have hk2_0 : u2.get 2#5 = s.get 2#5 + 4294967264#32 := (hw2.get (by decide)).trans hf2_0
          have hk2_1 : u2.word (s.get 2#5 + 4294967292#32) = s.get 1#5 := (hw2.word _).trans hf2_1
          have hk2_2 : u2.word (s.get 2#5 + 4294967288#32) = s.get 8#5 := (hw2.word _).trans hf2_2
          have hk2_3 : u2.word (s.get 2#5 + 4294967284#32) = s.get 9#5 := (hw2.word _).trans hf2_3
          have hk2_4 : u2.word (s.get 2#5 + 4294967280#32) = s.get 18#5 := (hw2.word _).trans hf2_4
          have hk2_5 : u2.word (s.get 2#5 + 4294967276#32) = s.get 19#5 := (hw2.word _).trans hf2_5
          have hk2_6 : u2.word (s.get 2#5 + 4294967272#32) = s.get 20#5 := (hw2.word _).trans hf2_6
          have hk2_7 : u2.word (s.get 2#5 + 4294967268#32) = s.get 21#5 := (hw2.word _).trans hf2_7
          have hk2_8 : u2.get 1#5 = s.get 1#5 := (hw2.get (by decide)).trans hf2_8
          have hk2_9 : u2.get 10#5 = s.get 10#5 := (hw2.get (by decide)).trans hf2_9
          have hk2_10 : u2.get 11#5 = s.get 11#5 := (hw2.get (by decide)).trans hf2_10
          have hk2_13 : u2.get 16#5 = s.get 16#5 := (hw2.get (by decide)).trans hf2_13
          have hk2_14 : u2.get 17#5 = s.get 17#5 := (hw2.get (by decide)).trans hf2_14
          have hk2_15 : u2.get 18#5 = s.get 15#5 := (hw2.get (by decide)).trans hf2_15
          have hk2_16 : u2.get 19#5 = s.get 14#5 := (hw2.get (by decide)).trans hf2_16
          cases b2
          · try simp only [Bool.false_eq_true, ↓reduceIte] at hv2 ⊢
            refine Gen.Returns.ok_iff.mpr ?_
            walk_out
            all_goals (
              subst_vars
              first
              | (refine Leads.here (show Back s false _ from ⟨by tidy, by wrote_all hc2, ?_⟩)
                 first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rw [ht2]; exact hv2) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
              | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
          · try simp only [↓reduceIte] at hv2 ⊢
            by_cases hz3 : tasks.val.length = 0
            · rw [most_urgent_empty tasks none hz3]
              refine Gen.Returns.bind (p := fun r => r = none) (Gen.Returns.ok_iff.mpr rfl) fun r hr => ?_
              subst hr
              try simp only []
              try dsimp only
              refine Gen.Returns.ok_iff.mpr ?_
              walk_out
              all_goals (
                subst_vars
                first
                | (refine Leads.here (show Back s false _ from ⟨by tidy, by wrote_all hc2, ?_⟩)
                   first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rw [ht2]; exact hv2) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
                | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
            · skip
              have link3 : Leads u2 fun w3 =>
                  (Most_urgent_call.Before tasks none w3 ∧ WroteIn [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5] (s.get 2#5 + 4294967264#32) 32 s w3 ∧ w3.get 2#5 = s.get 2#5 + 4294967264#32 ∧ w3.word (s.get 2#5 + 4294967292#32) = s.get 1#5 ∧ w3.word (s.get 2#5 + 4294967288#32) = s.get 8#5 ∧ w3.word (s.get 2#5 + 4294967284#32) = s.get 9#5 ∧ w3.word (s.get 2#5 + 4294967280#32) = s.get 18#5 ∧ w3.word (s.get 2#5 + 4294967276#32) = s.get 19#5 ∧ w3.word (s.get 2#5 + 4294967272#32) = s.get 20#5 ∧ w3.word (s.get 2#5 + 4294967268#32) = s.get 21#5 ∧ w3.get 1#5 = s.get 1#5 ∧ w3.get 10#5 = s.get 10#5 ∧ w3.get 11#5 = s.get 11#5 ∧ w3.get 16#5 = s.get 16#5 ∧ w3.get 17#5 = s.get 17#5 ∧ w3.get 18#5 = s.get 15#5 ∧ w3.get 19#5 = s.get 14#5) := by
                walk_all 0x80008162#32
                all_goals (
                  subst_vars
                  first
                  | (refine Leads.here ⟨⟨by is_loaded, by tidy, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wrote_since hc2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                     · exact Loaded.wrote_in h.most_urgent_call_callee (by wrote_since hc2) h.apart_most_urgent_call_callee
                     · first
                       | ((try clear hmost_urgent_call_r0); (first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE most_urgent_call_r0")
                       | ((first
                           | (tidy; done)
                           | (tidy; exact h.most_urgent_call_r0)
                           | (tidy; simp only [Slice.len_val]; exact h.most_urgent_call_r0)
                           | (tidy; simp only [Slice.len_val]; done)
                           | exact Steps.of_eq h.most_urgent_call_r0 (by tidy) (by tidy) rfl); trace "BOUND most_urgent_call_r0")
                     · first
                       | ((try clear hgiven_2); (first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE given_2")
                       | ((first
                           | (tidy; done)
                           | (tidy; exact h.given_2)
                           | (tidy; simp only [Slice.len_val]; exact h.given_2)
                           | (tidy; simp only [Slice.len_val]; done)
                           | exact Steps.of_eq h.given_2 (by tidy) (by tidy) rfl); trace "BOUND given_2")
                     · intro j hj
                       exact (h.most_urgent_call_table j hj).kept (Kept.of_eq (WroteIn.kept (rs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) (by wrote_since hc2) (Apart.row h.apart_settled_table (by omega))) (by bv_omega)) (by tidy) rfl
                     · first
                       | ((try clear hgiven_2); (first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE given_2")
                       | ((first
                           | (tidy; done)
                           | (tidy; exact h.given_2)
                           | (tidy; simp only [Slice.len_val]; exact h.given_2)
                           | (tidy; simp only [Slice.len_val]; done)
                           | exact Steps.of_eq h.given_2 (by tidy) (by tidy) rfl); trace "BOUND given_2")
                     · intro j hj
                       exact (h.most_urgent_call_row j hj).kept (Kept.of_eq (WroteIn.kept (rs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) (by wrote_since hc2) (Apart.row h.apart_settled_table (by omega))) (by bv_omega)) (by tidy) rfl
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
                     · tidy
                     · tidy
                     · tidy
                     · tidy
                     · tidy)
                  | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
              refine returns_after link3 fun w3 hl3 => ?_
              obtain ⟨hb3, hcw3, hf3_0, hf3_1, hf3_2, hf3_3, hf3_4, hf3_5, hf3_6, hf3_7, hf3_8, hf3_9, hf3_10, hf3_11, hf3_12, hf3_13, hf3_14⟩ := hl3
              refine returns_then (Most_urgent_call.called tasks none w3 hb3) fun o u3 hq3 => ?_
              obtain ⟨hpc3, hw3, hv3⟩ := hq3
              try obtain ⟨hv3, ht3⟩ := hv3
              have hc3 : WroteIn [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5] (s.get 2#5 + 4294967264#32) 32 s u3 := WroteIn.then (zs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) hcw3 (hw3.inside _ _) (by decide) (by decide)
              have hload3 : Loaded u3.mem entry code := hw3.1 ▸ hb3.loaded
              have hk3_0 : u3.get 2#5 = s.get 2#5 + 4294967264#32 := (hw3.get (by decide)).trans hf3_0
              have hk3_1 : u3.word (s.get 2#5 + 4294967292#32) = s.get 1#5 := (hw3.word _).trans hf3_1
              have hk3_2 : u3.word (s.get 2#5 + 4294967288#32) = s.get 8#5 := (hw3.word _).trans hf3_2
              have hk3_3 : u3.word (s.get 2#5 + 4294967284#32) = s.get 9#5 := (hw3.word _).trans hf3_3
              have hk3_4 : u3.word (s.get 2#5 + 4294967280#32) = s.get 18#5 := (hw3.word _).trans hf3_4
              have hk3_5 : u3.word (s.get 2#5 + 4294967276#32) = s.get 19#5 := (hw3.word _).trans hf3_5
              have hk3_6 : u3.word (s.get 2#5 + 4294967272#32) = s.get 20#5 := (hw3.word _).trans hf3_6
              have hk3_7 : u3.word (s.get 2#5 + 4294967268#32) = s.get 21#5 := (hw3.word _).trans hf3_7
              have hk3_13 : u3.get 18#5 = s.get 15#5 := (hw3.get (by decide)).trans hf3_13
              have hk3_14 : u3.get 19#5 = s.get 14#5 := (hw3.get (by decide)).trans hf3_14
              rcases o with _ | next
              · try simp only [MC.Find.SelftestUrgent.Most_urgent.Kept] at hv3
                try dsimp only
                refine Gen.Returns.ok_iff.mpr ?_
                walk_out
                all_goals (
                  subst_vars
                  first
                  | (refine Leads.here (show Back s false _ from ⟨by tidy, by wrote_all hc3, ?_⟩)
                     first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (tidy; exact hv3) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rw [ht2]; exact hv2) | (tidy; rw [ht3]; exact hv3) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
                  | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
              · try simp only [MC.Find.SelftestUrgent.Most_urgent.Kept] at hv3
                try obtain ⟨hv3, ht3, hn3⟩ := hv3
                try dsimp only
                refine Gen.Returns.ok_iff.mpr ?_
                walk_out
                all_goals (
                  subst_vars
                  first
                  | (refine Leads.here (show Back s (tid = next) _ from ⟨by tidy, by wrote_all hc3, ?_⟩)
                     first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (tidy; exact hv3) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rw [ht2]; exact hv2) | (tidy; rw [ht3]; exact hv3) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
                  | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
      · skip
        have link1 : Leads u0 fun w1 =>
            (Waits_permitted.Before tasks channels w1 ∧ WroteIn [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5] (s.get 2#5 + 4294967264#32) 32 s w1 ∧ w1.get 2#5 = s.get 2#5 + 4294967264#32 ∧ w1.word (s.get 2#5 + 4294967292#32) = s.get 1#5 ∧ w1.word (s.get 2#5 + 4294967288#32) = s.get 8#5 ∧ w1.word (s.get 2#5 + 4294967284#32) = s.get 9#5 ∧ w1.word (s.get 2#5 + 4294967280#32) = s.get 18#5 ∧ w1.word (s.get 2#5 + 4294967276#32) = s.get 19#5 ∧ w1.word (s.get 2#5 + 4294967272#32) = s.get 20#5 ∧ w1.word (s.get 2#5 + 4294967268#32) = s.get 21#5 ∧ w1.get 1#5 = s.get 1#5 ∧ w1.get 10#5 = s.get 10#5 ∧ w1.get 11#5 = s.get 11#5 ∧ w1.get 12#5 = s.get 12#5 ∧ w1.get 13#5 = s.get 13#5 ∧ w1.get 16#5 = s.get 16#5 ∧ w1.get 17#5 = s.get 17#5 ∧ w1.get 18#5 = s.get 15#5 ∧ w1.get 19#5 = s.get 14#5 ∧ w1.get 5#5 = ((s.get 11#5 <<< 4) + (s.get 11#5 <<< 6))) := by
          walk_all 0x800080c6#32
          all_goals (
            subst_vars
            first
            | (refine Leads.here ⟨⟨by is_loaded, by tidy, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wrote_since hc0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
               · first
                 | ((try clear hgiven_2); (first | (tidy; done) | (tidy; exact hv0) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE given_2")
                 | ((first
                     | (tidy; done)
                     | (tidy; exact h.given_2)
                     | (tidy; simp only [Slice.len_val]; exact h.given_2)
                     | (tidy; simp only [Slice.len_val]; done)
                     | exact Steps.of_eq h.given_2 (by tidy) (by tidy) rfl); trace "BOUND given_2")
               · (have := hz1; omega)
               · intro j hj
                 exact (h.waits_permitted_table j hj).kept (Kept.of_eq (WroteIn.kept (rs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) (by wrote_since hc0) (Apart.row h.apart_settled_table (by omega))) (by bv_omega)) (by tidy) rfl
               · first
                 | ((try clear hwaits_permitted_inner_more); (first | (tidy; done) | (tidy; exact hv0) | (have := h.settled_r0; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE waits_permitted_inner_more")
                 | ((first
                     | (tidy; done)
                     | (tidy; exact h.waits_permitted_inner_more)
                     | (tidy; simp only [Slice.len_val]; exact h.waits_permitted_inner_more)
                     | (tidy; simp only [Slice.len_val]; done)
                     | exact Steps.of_eq h.waits_permitted_inner_more (by tidy) (by tidy) rfl); trace "BOUND waits_permitted_inner_more")
               · first
                 | ((try clear hwaits_permitted_inner_rest); (first | (tidy; done) | (tidy; exact hv0) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE waits_permitted_inner_rest")
                 | ((first
                     | (tidy; done)
                     | (tidy; exact h.waits_permitted_inner_rest)
                     | (tidy; simp only [Slice.len_val]; exact h.waits_permitted_inner_rest)
                     | (tidy; simp only [Slice.len_val]; done)
                     | exact Steps.of_eq h.waits_permitted_inner_rest (by tidy) (by tidy) rfl); trace "BOUND waits_permitted_inner_rest")
               · intro j hj
                 exact (h.waits_permitted_inner_table j hj).kept (Kept.of_eq (WroteIn.kept (rs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) (by wrote_since hc0) (Apart.row h.apart_waits_permitted_inner_table (by omega))) (by bv_omega)) (by tidy) rfl
               · first
                 | ((try clear hwaits_permitted_guard0); (first | (tidy; done) | (tidy; exact hv0) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE waits_permitted_guard0")
                 | ((first
                     | (tidy; done)
                     | (tidy; exact h.waits_permitted_guard0)
                     | (tidy; simp only [Slice.len_val]; exact h.waits_permitted_guard0)
                     | (tidy; simp only [Slice.len_val]; done)
                     | exact Steps.of_eq h.waits_permitted_guard0 (by tidy) (by tidy) rfl); trace "BOUND waits_permitted_guard0")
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
               · tidy
               · tidy
               · tidy
               · tidy
               · tidy
               · tidy
               · tidy
               · tidy)
            | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
        refine returns_after link1 fun w1 hl1 => ?_
        obtain ⟨hb1, hcw1, hf1_0, hf1_1, hf1_2, hf1_3, hf1_4, hf1_5, hf1_6, hf1_7, hf1_8, hf1_9, hf1_10, hf1_11, hf1_12, hf1_13, hf1_14, hf1_15, hf1_16, hf1_17⟩ := hl1
        refine returns_then (Waits_permitted.called tasks channels w1 hb1) fun b1 u1 hq1 => ?_
        obtain ⟨hpc1, hw1, hv1⟩ := hq1
        try obtain ⟨hv1, ht1⟩ := hv1
        have hc1 : WroteIn [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5] (s.get 2#5 + 4294967264#32) 32 s u1 := WroteIn.then (zs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) hcw1 (hw1.inside _ _) (by decide) (by decide)
        have hload1 : Loaded u1.mem entry code := hw1.1 ▸ hb1.loaded
        have hk1_0 : u1.get 2#5 = s.get 2#5 + 4294967264#32 := (hw1.get (by decide)).trans hf1_0
        have hk1_1 : u1.word (s.get 2#5 + 4294967292#32) = s.get 1#5 := (hw1.word _).trans hf1_1
        have hk1_2 : u1.word (s.get 2#5 + 4294967288#32) = s.get 8#5 := (hw1.word _).trans hf1_2
        have hk1_3 : u1.word (s.get 2#5 + 4294967284#32) = s.get 9#5 := (hw1.word _).trans hf1_3
        have hk1_4 : u1.word (s.get 2#5 + 4294967280#32) = s.get 18#5 := (hw1.word _).trans hf1_4
        have hk1_5 : u1.word (s.get 2#5 + 4294967276#32) = s.get 19#5 := (hw1.word _).trans hf1_5
        have hk1_6 : u1.word (s.get 2#5 + 4294967272#32) = s.get 20#5 := (hw1.word _).trans hf1_6
        have hk1_7 : u1.word (s.get 2#5 + 4294967268#32) = s.get 21#5 := (hw1.word _).trans hf1_7
        have hk1_8 : u1.get 1#5 = s.get 1#5 := (hw1.get (by decide)).trans hf1_8
        have hk1_9 : u1.get 10#5 = s.get 10#5 := (hw1.get (by decide)).trans hf1_9
        have hk1_10 : u1.get 11#5 = s.get 11#5 := (hw1.get (by decide)).trans hf1_10
        have hk1_12 : u1.get 13#5 = s.get 13#5 := (hw1.get (by decide)).trans hf1_12
        have hk1_15 : u1.get 18#5 = s.get 15#5 := (hw1.get (by decide)).trans hf1_15
        have hk1_16 : u1.get 19#5 = s.get 14#5 := (hw1.get (by decide)).trans hf1_16
        have hk1_17 : u1.get 5#5 = ((s.get 11#5 <<< 4) + (s.get 11#5 <<< 6)) := (hw1.get (by decide)).trans hf1_17
        cases b1
        · try simp only [Bool.false_eq_true, ↓reduceIte] at hv1 ⊢
          refine Gen.Returns.ok_iff.mpr ?_
          walk_out
          all_goals (
            subst_vars
            first
            | (refine Leads.here (show Back s false _ from ⟨by tidy, by wrote_all hc1, ?_⟩)
               first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
            | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
        · try simp only [↓reduceIte] at hv1 ⊢
          by_cases hz2 : tasks.val.length = 0
          · rw [attentive_empty tasks hz2]
            refine Gen.Returns.bind (p := fun r => r = true) (Gen.Returns.ok_iff.mpr rfl) fun r hr => ?_
            subst hr
            try simp only []
            simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hz3 : tasks.val.length = 0
            · rw [most_urgent_empty tasks none hz3]
              refine Gen.Returns.bind (p := fun r => r = none) (Gen.Returns.ok_iff.mpr rfl) fun r hr => ?_
              subst hr
              try simp only []
              try dsimp only
              refine Gen.Returns.ok_iff.mpr ?_
              walk_out
              all_goals (
                subst_vars
                first
                | (refine Leads.here (show Back s false _ from ⟨by tidy, by wrote_all hc1, ?_⟩)
                   first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
                | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
            · skip
              have link3 : Leads u1 fun w3 =>
                  (Most_urgent_call.Before tasks none w3 ∧ WroteIn [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5] (s.get 2#5 + 4294967264#32) 32 s w3 ∧ w3.get 2#5 = s.get 2#5 + 4294967264#32 ∧ w3.word (s.get 2#5 + 4294967292#32) = s.get 1#5 ∧ w3.word (s.get 2#5 + 4294967288#32) = s.get 8#5 ∧ w3.word (s.get 2#5 + 4294967284#32) = s.get 9#5 ∧ w3.word (s.get 2#5 + 4294967280#32) = s.get 18#5 ∧ w3.word (s.get 2#5 + 4294967276#32) = s.get 19#5 ∧ w3.word (s.get 2#5 + 4294967272#32) = s.get 20#5 ∧ w3.word (s.get 2#5 + 4294967268#32) = s.get 21#5 ∧ w3.get 1#5 = s.get 1#5 ∧ w3.get 10#5 = s.get 10#5 ∧ w3.get 11#5 = s.get 11#5 ∧ w3.get 13#5 = s.get 13#5 ∧ w3.get 18#5 = s.get 15#5 ∧ w3.get 19#5 = s.get 14#5 ∧ w3.get 5#5 = ((s.get 11#5 <<< 4) + (s.get 11#5 <<< 6))) := by
                walk_all 0x80008162#32
                all_goals (
                  subst_vars
                  first
                  | (refine Leads.here ⟨⟨by is_loaded, by tidy, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wrote_since hc1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                     · exact Loaded.wrote_in h.most_urgent_call_callee (by wrote_since hc1) h.apart_most_urgent_call_callee
                     · first
                       | ((try clear hmost_urgent_call_r0); (first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE most_urgent_call_r0")
                       | ((first
                           | (tidy; done)
                           | (tidy; exact h.most_urgent_call_r0)
                           | (tidy; simp only [Slice.len_val]; exact h.most_urgent_call_r0)
                           | (tidy; simp only [Slice.len_val]; done)
                           | exact Steps.of_eq h.most_urgent_call_r0 (by tidy) (by tidy) rfl); trace "BOUND most_urgent_call_r0")
                     · first
                       | ((try clear hgiven_2); (first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE given_2")
                       | ((first
                           | (tidy; done)
                           | (tidy; exact h.given_2)
                           | (tidy; simp only [Slice.len_val]; exact h.given_2)
                           | (tidy; simp only [Slice.len_val]; done)
                           | exact Steps.of_eq h.given_2 (by tidy) (by tidy) rfl); trace "BOUND given_2")
                     · intro j hj
                       exact (h.most_urgent_call_table j hj).kept (Kept.of_eq (WroteIn.kept (rs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) (by wrote_since hc1) (Apart.row h.apart_settled_table (by omega))) (by bv_omega)) (by tidy) rfl
                     · first
                       | ((try clear hgiven_2); (first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE given_2")
                       | ((first
                           | (tidy; done)
                           | (tidy; exact h.given_2)
                           | (tidy; simp only [Slice.len_val]; exact h.given_2)
                           | (tidy; simp only [Slice.len_val]; done)
                           | exact Steps.of_eq h.given_2 (by tidy) (by tidy) rfl); trace "BOUND given_2")
                     · intro j hj
                       exact (h.most_urgent_call_row j hj).kept (Kept.of_eq (WroteIn.kept (rs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) (by wrote_since hc1) (Apart.row h.apart_settled_table (by omega))) (by bv_omega)) (by tidy) rfl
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
                     · tidy
                     · tidy
                     · tidy
                     · tidy
                     · tidy)
                  | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
              refine returns_after link3 fun w3 hl3 => ?_
              obtain ⟨hb3, hcw3, hf3_0, hf3_1, hf3_2, hf3_3, hf3_4, hf3_5, hf3_6, hf3_7, hf3_8, hf3_9, hf3_10, hf3_11, hf3_12, hf3_13, hf3_14⟩ := hl3
              refine returns_then (Most_urgent_call.called tasks none w3 hb3) fun o u3 hq3 => ?_
              obtain ⟨hpc3, hw3, hv3⟩ := hq3
              try obtain ⟨hv3, ht3⟩ := hv3
              have hc3 : WroteIn [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5] (s.get 2#5 + 4294967264#32) 32 s u3 := WroteIn.then (zs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) hcw3 (hw3.inside _ _) (by decide) (by decide)
              have hload3 : Loaded u3.mem entry code := hw3.1 ▸ hb3.loaded
              have hk3_0 : u3.get 2#5 = s.get 2#5 + 4294967264#32 := (hw3.get (by decide)).trans hf3_0
              have hk3_1 : u3.word (s.get 2#5 + 4294967292#32) = s.get 1#5 := (hw3.word _).trans hf3_1
              have hk3_2 : u3.word (s.get 2#5 + 4294967288#32) = s.get 8#5 := (hw3.word _).trans hf3_2
              have hk3_3 : u3.word (s.get 2#5 + 4294967284#32) = s.get 9#5 := (hw3.word _).trans hf3_3
              have hk3_4 : u3.word (s.get 2#5 + 4294967280#32) = s.get 18#5 := (hw3.word _).trans hf3_4
              have hk3_5 : u3.word (s.get 2#5 + 4294967276#32) = s.get 19#5 := (hw3.word _).trans hf3_5
              have hk3_6 : u3.word (s.get 2#5 + 4294967272#32) = s.get 20#5 := (hw3.word _).trans hf3_6
              have hk3_7 : u3.word (s.get 2#5 + 4294967268#32) = s.get 21#5 := (hw3.word _).trans hf3_7
              have hk3_11 : u3.get 13#5 = s.get 13#5 := (hw3.get (by decide)).trans hf3_11
              have hk3_12 : u3.get 18#5 = s.get 15#5 := (hw3.get (by decide)).trans hf3_12
              have hk3_13 : u3.get 19#5 = s.get 14#5 := (hw3.get (by decide)).trans hf3_13
              rcases o with _ | next
              · try simp only [MC.Find.SelftestUrgent.Most_urgent.Kept] at hv3
                try dsimp only
                refine Gen.Returns.ok_iff.mpr ?_
                walk_out
                all_goals (
                  subst_vars
                  first
                  | (refine Leads.here (show Back s false _ from ⟨by tidy, by wrote_all hc3, ?_⟩)
                     first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (tidy; exact hv3) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rw [ht2]; exact hv2) | (tidy; rw [ht3]; exact hv3) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
                  | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
              · try simp only [MC.Find.SelftestUrgent.Most_urgent.Kept] at hv3
                try obtain ⟨hv3, ht3, hn3⟩ := hv3
                try dsimp only
                refine Gen.Returns.ok_iff.mpr ?_
                walk_out
                all_goals (
                  subst_vars
                  first
                  | (refine Leads.here (show Back s (tid = next) _ from ⟨by tidy, by wrote_all hc3, ?_⟩)
                     first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (tidy; exact hv3) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rw [ht2]; exact hv2) | (tidy; rw [ht3]; exact hv3) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
                  | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
          · skip
            have link2 : Leads u1 fun w2 =>
                (Attentive.Before tasks w2 ∧ WroteIn [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5] (s.get 2#5 + 4294967264#32) 32 s w2 ∧ w2.get 2#5 = s.get 2#5 + 4294967264#32 ∧ w2.word (s.get 2#5 + 4294967292#32) = s.get 1#5 ∧ w2.word (s.get 2#5 + 4294967288#32) = s.get 8#5 ∧ w2.word (s.get 2#5 + 4294967284#32) = s.get 9#5 ∧ w2.word (s.get 2#5 + 4294967280#32) = s.get 18#5 ∧ w2.word (s.get 2#5 + 4294967276#32) = s.get 19#5 ∧ w2.word (s.get 2#5 + 4294967272#32) = s.get 20#5 ∧ w2.word (s.get 2#5 + 4294967268#32) = s.get 21#5 ∧ w2.get 1#5 = s.get 1#5 ∧ w2.get 10#5 = s.get 10#5 ∧ w2.get 11#5 = s.get 11#5 ∧ w2.get 13#5 = s.get 13#5 ∧ w2.get 18#5 = s.get 15#5 ∧ w2.get 19#5 = s.get 14#5 ∧ w2.get 5#5 = ((s.get 11#5 <<< 4) + (s.get 11#5 <<< 6))) := by
              walk_all 0x80008128#32
              all_goals (
                subst_vars
                first
                | (refine Leads.here ⟨⟨by is_loaded, by tidy, ?_, ?_, ?_⟩, by wrote_since hc1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                   · first
                     | ((try clear hattentive_rest); (first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE attentive_rest")
                     | ((first
                         | (tidy; done)
                         | (tidy; exact h.attentive_rest)
                         | (tidy; simp only [Slice.len_val]; exact h.attentive_rest)
                         | (tidy; simp only [Slice.len_val]; done)
                         | exact Steps.of_eq h.attentive_rest (by tidy) (by tidy) rfl); trace "BOUND attentive_rest")
                   · (have := hz2; omega)
                   · intro j hj
                     exact (h.attentive_table j hj).kept (Kept.of_eq (WroteIn.kept (rs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) (by wrote_since hc1) (Apart.row h.apart_settled_table (by omega))) (by bv_omega)) (by tidy) rfl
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
                   · tidy
                   · tidy
                   · tidy
                   · tidy
                   · tidy)
                | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
            refine returns_after link2 fun w2 hl2 => ?_
            obtain ⟨hb2, hcw2, hf2_0, hf2_1, hf2_2, hf2_3, hf2_4, hf2_5, hf2_6, hf2_7, hf2_8, hf2_9, hf2_10, hf2_11, hf2_12, hf2_13, hf2_14⟩ := hl2
            refine returns_then (Attentive.called tasks w2 hb2) fun b2 u2 hq2 => ?_
            obtain ⟨hpc2, hw2, hv2⟩ := hq2
            try obtain ⟨hv2, ht2⟩ := hv2
            have hc2 : WroteIn [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5] (s.get 2#5 + 4294967264#32) 32 s u2 := WroteIn.then (zs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) hcw2 (hw2.inside _ _) (by decide) (by decide)
            have hload2 : Loaded u2.mem entry code := hw2.1 ▸ hb2.loaded
            have hk2_0 : u2.get 2#5 = s.get 2#5 + 4294967264#32 := (hw2.get (by decide)).trans hf2_0
            have hk2_1 : u2.word (s.get 2#5 + 4294967292#32) = s.get 1#5 := (hw2.word _).trans hf2_1
            have hk2_2 : u2.word (s.get 2#5 + 4294967288#32) = s.get 8#5 := (hw2.word _).trans hf2_2
            have hk2_3 : u2.word (s.get 2#5 + 4294967284#32) = s.get 9#5 := (hw2.word _).trans hf2_3
            have hk2_4 : u2.word (s.get 2#5 + 4294967280#32) = s.get 18#5 := (hw2.word _).trans hf2_4
            have hk2_5 : u2.word (s.get 2#5 + 4294967276#32) = s.get 19#5 := (hw2.word _).trans hf2_5
            have hk2_6 : u2.word (s.get 2#5 + 4294967272#32) = s.get 20#5 := (hw2.word _).trans hf2_6
            have hk2_7 : u2.word (s.get 2#5 + 4294967268#32) = s.get 21#5 := (hw2.word _).trans hf2_7
            have hk2_8 : u2.get 1#5 = s.get 1#5 := (hw2.get (by decide)).trans hf2_8
            have hk2_9 : u2.get 10#5 = s.get 10#5 := (hw2.get (by decide)).trans hf2_9
            have hk2_10 : u2.get 11#5 = s.get 11#5 := (hw2.get (by decide)).trans hf2_10
            have hk2_12 : u2.get 18#5 = s.get 15#5 := (hw2.get (by decide)).trans hf2_12
            have hk2_13 : u2.get 19#5 = s.get 14#5 := (hw2.get (by decide)).trans hf2_13
            cases b2
            · try simp only [Bool.false_eq_true, ↓reduceIte] at hv2 ⊢
              refine Gen.Returns.ok_iff.mpr ?_
              walk_out
              all_goals (
                subst_vars
                first
                | (refine Leads.here (show Back s false _ from ⟨by tidy, by wrote_all hc2, ?_⟩)
                   first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rw [ht2]; exact hv2) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
                | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
            · try simp only [↓reduceIte] at hv2 ⊢
              by_cases hz3 : tasks.val.length = 0
              · rw [most_urgent_empty tasks none hz3]
                refine Gen.Returns.bind (p := fun r => r = none) (Gen.Returns.ok_iff.mpr rfl) fun r hr => ?_
                subst hr
                try simp only []
                try dsimp only
                refine Gen.Returns.ok_iff.mpr ?_
                walk_out
                all_goals (
                  subst_vars
                  first
                  | (refine Leads.here (show Back s false _ from ⟨by tidy, by wrote_all hc2, ?_⟩)
                     first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rw [ht2]; exact hv2) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
                  | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
              · skip
                have link3 : Leads u2 fun w3 =>
                    (Most_urgent_call.Before tasks none w3 ∧ WroteIn [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5] (s.get 2#5 + 4294967264#32) 32 s w3 ∧ w3.get 2#5 = s.get 2#5 + 4294967264#32 ∧ w3.word (s.get 2#5 + 4294967292#32) = s.get 1#5 ∧ w3.word (s.get 2#5 + 4294967288#32) = s.get 8#5 ∧ w3.word (s.get 2#5 + 4294967284#32) = s.get 9#5 ∧ w3.word (s.get 2#5 + 4294967280#32) = s.get 18#5 ∧ w3.word (s.get 2#5 + 4294967276#32) = s.get 19#5 ∧ w3.word (s.get 2#5 + 4294967272#32) = s.get 20#5 ∧ w3.word (s.get 2#5 + 4294967268#32) = s.get 21#5 ∧ w3.get 1#5 = s.get 1#5 ∧ w3.get 10#5 = s.get 10#5 ∧ w3.get 11#5 = s.get 11#5 ∧ w3.get 18#5 = s.get 15#5 ∧ w3.get 19#5 = s.get 14#5) := by
                  walk_all 0x80008162#32
                  all_goals (
                    subst_vars
                    first
                    | (refine Leads.here ⟨⟨by is_loaded, by tidy, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wrote_since hc2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                       · exact Loaded.wrote_in h.most_urgent_call_callee (by wrote_since hc2) h.apart_most_urgent_call_callee
                       · first
                         | ((try clear hmost_urgent_call_r0); (first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE most_urgent_call_r0")
                         | ((first
                             | (tidy; done)
                             | (tidy; exact h.most_urgent_call_r0)
                             | (tidy; simp only [Slice.len_val]; exact h.most_urgent_call_r0)
                             | (tidy; simp only [Slice.len_val]; done)
                             | exact Steps.of_eq h.most_urgent_call_r0 (by tidy) (by tidy) rfl); trace "BOUND most_urgent_call_r0")
                       · first
                         | ((try clear hgiven_2); (first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE given_2")
                         | ((first
                             | (tidy; done)
                             | (tidy; exact h.given_2)
                             | (tidy; simp only [Slice.len_val]; exact h.given_2)
                             | (tidy; simp only [Slice.len_val]; done)
                             | exact Steps.of_eq h.given_2 (by tidy) (by tidy) rfl); trace "BOUND given_2")
                       · intro j hj
                         exact (h.most_urgent_call_table j hj).kept (Kept.of_eq (WroteIn.kept (rs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) (by wrote_since hc2) (Apart.row h.apart_settled_table (by omega))) (by bv_omega)) (by tidy) rfl
                       · first
                         | ((try clear hgiven_2); (first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE given_2")
                         | ((first
                             | (tidy; done)
                             | (tidy; exact h.given_2)
                             | (tidy; simp only [Slice.len_val]; exact h.given_2)
                             | (tidy; simp only [Slice.len_val]; done)
                             | exact Steps.of_eq h.given_2 (by tidy) (by tidy) rfl); trace "BOUND given_2")
                       · intro j hj
                         exact (h.most_urgent_call_row j hj).kept (Kept.of_eq (WroteIn.kept (rs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) (by wrote_since hc2) (Apart.row h.apart_settled_table (by omega))) (by bv_omega)) (by tidy) rfl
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
                       · tidy
                       · tidy
                       · tidy)
                    | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
                refine returns_after link3 fun w3 hl3 => ?_
                obtain ⟨hb3, hcw3, hf3_0, hf3_1, hf3_2, hf3_3, hf3_4, hf3_5, hf3_6, hf3_7, hf3_8, hf3_9, hf3_10, hf3_11, hf3_12⟩ := hl3
                refine returns_then (Most_urgent_call.called tasks none w3 hb3) fun o u3 hq3 => ?_
                obtain ⟨hpc3, hw3, hv3⟩ := hq3
                try obtain ⟨hv3, ht3⟩ := hv3
                have hc3 : WroteIn [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5] (s.get 2#5 + 4294967264#32) 32 s u3 := WroteIn.then (zs := [1#5, 2#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 28#5, 29#5, 30#5, 31#5]) hcw3 (hw3.inside _ _) (by decide) (by decide)
                have hload3 : Loaded u3.mem entry code := hw3.1 ▸ hb3.loaded
                have hk3_0 : u3.get 2#5 = s.get 2#5 + 4294967264#32 := (hw3.get (by decide)).trans hf3_0
                have hk3_1 : u3.word (s.get 2#5 + 4294967292#32) = s.get 1#5 := (hw3.word _).trans hf3_1
                have hk3_2 : u3.word (s.get 2#5 + 4294967288#32) = s.get 8#5 := (hw3.word _).trans hf3_2
                have hk3_3 : u3.word (s.get 2#5 + 4294967284#32) = s.get 9#5 := (hw3.word _).trans hf3_3
                have hk3_4 : u3.word (s.get 2#5 + 4294967280#32) = s.get 18#5 := (hw3.word _).trans hf3_4
                have hk3_5 : u3.word (s.get 2#5 + 4294967276#32) = s.get 19#5 := (hw3.word _).trans hf3_5
                have hk3_6 : u3.word (s.get 2#5 + 4294967272#32) = s.get 20#5 := (hw3.word _).trans hf3_6
                have hk3_7 : u3.word (s.get 2#5 + 4294967268#32) = s.get 21#5 := (hw3.word _).trans hf3_7
                have hk3_11 : u3.get 18#5 = s.get 15#5 := (hw3.get (by decide)).trans hf3_11
                have hk3_12 : u3.get 19#5 = s.get 14#5 := (hw3.get (by decide)).trans hf3_12
                rcases o with _ | next
                · try simp only [MC.Find.SelftestUrgent.Most_urgent.Kept] at hv3
                  try dsimp only
                  refine Gen.Returns.ok_iff.mpr ?_
                  walk_out
                  all_goals (
                    subst_vars
                    first
                    | (refine Leads.here (show Back s false _ from ⟨by tidy, by wrote_all hc3, ?_⟩)
                       first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (tidy; exact hv3) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rw [ht2]; exact hv2) | (tidy; rw [ht3]; exact hv3) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
                    | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
                · try simp only [MC.Find.SelftestUrgent.Most_urgent.Kept] at hv3
                  try obtain ⟨hv3, ht3, hn3⟩ := hv3
                  try dsimp only
                  refine Gen.Returns.ok_iff.mpr ?_
                  walk_out
                  all_goals (
                    subst_vars
                    first
                    | (refine Leads.here (show Back s (tid = next) _ from ⟨by tidy, by wrote_all hc3, ?_⟩)
                       first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (tidy; exact hv3) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rw [ht2]; exact hv2) | (tidy; rw [ht3]; exact hv3) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
                    | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.most_urgent_call_r0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))

section
open DeRTOS.Spec DeRTOS.Proofs

/-- With what is proven of the source (`consistent_spec`). -/
theorem computes (tasks : Slice task.Task) (channels : Slice config.Channel) (tid : Std.Usize) (last : Std.U64) (s : State) (h : Before tasks channels tid last s) :
    kernel.consistent tasks channels (some tid) last ⦃ r =>
      (r = true ↔ Consistent tasks.val channels.val (answer (some tid)) last.val) ∧ Leads s (Back s r) ⦄ :=
  meets (DeRTOS.Proofs.consistent_spec tasks channels (some tid) last) (returns tasks channels tid last s h)

end

#print axioms computes

end MC.Find.SelftestConsistent.WholeConsistentSomeTid
