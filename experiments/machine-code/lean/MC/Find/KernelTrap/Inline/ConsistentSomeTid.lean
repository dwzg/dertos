import MC.Find.KernelTrap.Before.Attentive
import MC.Find.KernelTrap.Before.Most_urgent
import MC.Find.KernelTrap.Before.Settled
import MC.Find.KernelTrap.Before.Waits_permitted
import MC.Find.Frame
import DeRTOS.Proofs.Kernel

/-!
# `kernel.consistent` in its caller, from its first stretch to where the caller goes on

Written by `tools/whole.py`. The compiler put the function into its
caller. The model's function calls 4 functions with a loop each:
`kernel.settled`, `kernel.waits_permitted`, `kernel.attentive`, `sched.most_urgent`. The machine's code for them is the stretches
`Settled`, `Waits_permitted`, `Attentive`, `Most_urgent`; the code between them and behind them decides where
the caller goes on: to 0x80004f86 where the result is true, to
0x80005016 where it is false. Where a table may be empty both cases are
taken: the stretch, or the code that passes its loop by.
-/

open MC MC.Image.KernelTrap
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.KernelTrap.InlineConsistentSomeTid

/-- At the first stretch: where the arguments are, and what the
stretches ask for that the code does not make, and where the words of the stack lie that the code stores to. -/
structure Before (tasks : Slice task.Task) (channels : Slice config.Channel) (tid : Std.Usize) (last : Std.U64) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = 0x80004e26#32
  given_0 : s.get 19#5 ≠ 4294967295#32
  given_1 : (s.get 19#5).toNat = tid.val
  given_2 : tasks.val.length = 2
  settled_r0 : wide (s.get 23#5) (s.get 27#5) = last.val
  settled_table : ∀ j (h : 0 + j < tasks.val.length), Settled.Entry s (if j = 0 then (s.get 2#5 + 216#32) else s.get 20#5) tasks.val[0 + j]
  waits_permitted_table : ∀ j (h : 0 + j < tasks.val.length), Waits_permitted.Entry s (if j = 0 then (s.get 2#5 + 216#32) else s.get 20#5) tasks.val[0 + j]
  waits_permitted_inner_more : 0 < channels.val.length
  waits_permitted_inner_rest : Steps ((s.word (s.get 2#5 + 72#32) + 4#32)) (((s.get 18#5 <<< 3)) + (s.word (s.get 2#5 + 72#32) + 4#32)) 8 channels.val.length
  waits_permitted_inner_table : ∀ j (h : j < channels.val.length), MC.Find.KernelTrap.Permitted.Entry s ((s.word (s.get 2#5 + 72#32) + 4#32) + BitVec.ofNat 32 (8 * j)) channels.val[j]
  waits_permitted_guard0 : s.get 18#5 ≠ 0#32
  attentive_rest : Steps (s.get 2#5 + 288#32) (s.get 2#5 + 448#32) 80 (tasks.val.length - 0)
  attentive_table : ∀ j (h : 0 + j < tasks.val.length), Attentive.Entry s ((s.get 2#5 + 288#32) + BitVec.ofNat 32 (80 * j)) tasks.val[0 + j]
  most_urgent_table : ∀ j (h : 0 + j < tasks.val.length), Most_urgent.Entry s (if j = 0 then (s.get 2#5 + 216#32) else s.get 20#5) tasks.val[0 + j]
  most_urgent_all0 : ∀ h : 0 < tasks.val.length, Most_urgent.Entry s (s.get 2#5 + 216#32) tasks.val[0]
  most_urgent_all1 : ∀ h : 1 < tasks.val.length, Most_urgent.Entry s ((s.get 2#5 + 216#32) + 80#32) tasks.val[1]
  apart_settled_table0 : Apart (s.get 2#5 + 216#32) 80 (s.get 2#5 + 12#32) 52
  apart_settled_table1 : Apart (s.get 20#5) 80 (s.get 2#5 + 12#32) 52
  apart_waits_permitted_inner_table : Apart (s.word (s.get 2#5 + 72#32)) (8 * channels.val.length) (s.get 2#5 + 12#32) 52
  apart_attentive_table : Apart (s.get 2#5 + 216#32) (80 * tasks.val.length) (s.get 2#5 + 12#32) 52
  apart_most_urgent_all1 : Apart ((s.get 2#5 + 216#32) + 80#32) 80 (s.get 2#5 + 12#32) 52
  code_frame : Apart entry code.size (s.get 2#5 + 12#32) 52

/-- Where the caller goes on, which the result decides, and of the
state `s0` at the first stretch the memory outside the words of the stack that the code stores to and every register that the
code does not write. -/
def Back (s0 : State) (r : Bool) (s : State) : Prop :=
  s.pc = (if r then 0x80004f86#32 else 0x80005016#32) ∧ WroteAll [5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5] [(s0.get 2#5 + 12#32, 4), (s0.get 2#5 + 60#32, 4)] s0 s

set_option hygiene false in
/-- What the machine wrote since the first state, before the frame is left. -/
local macro "wrote_since " base:term : tactic => `(tactic| (
  (repeat (with_reducible first | refine WroteIn.jump ?_ _ | refine WroteIn.set ?_ (by decide) _ | refine WroteIn.put ?_ _ _ ?_ | refine Wrote.jump ?_ _ | refine Wrote.set ?_ (by decide) _))
  all_goals first | exact $base | exact Wrote.inside $base _ _ | (simp; done) | bv_omega))

set_option hygiene false in
/-- As `wrote_since`, of the words of the stack that the code stores to. -/
local macro "wrote_since_all " base:term : tactic => `(tactic| (
  repeat (with_reducible first
    | refine WroteAll.jump ?_ _
    | (refine WroteAll.set ?_ ?hr _; case hr => decide)
    | (refine WroteAll.put ?_ _ _ (List.mem_cons_self ..) ?hb; case hb => bv_omega)
    | (refine WroteAll.put ?_ _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ?hb; case hb => bv_omega))
  first | exact $base | exact Wrote.all $base _))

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
  have hc : WroteAll [5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5] [(s.get 2#5 + 12#32, 4), (s.get 2#5 + 60#32, 4)] s s := WroteAll.none _ _ _
  have hin : ∀ p ∈ [(s.get 2#5 + 12#32, 4), (s.get 2#5 + 60#32, 4)], (p.1 - (s.get 2#5 + 12#32)).toNat + p.2 ≤ 52 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    repeat' apply And.intro
    all_goals bv_omega
  have hload := h.loaded
  have hpc := h.pc
  have hcf := h.code_frame
  have hgiven_0 := h.given_0
  have hgiven_1 := h.given_1
  have hgiven_2 := h.given_2
  have hsettled_r0 := h.settled_r0
  have hwaits_permitted_inner_more := h.waits_permitted_inner_more
  have hwaits_permitted_guard0 := h.waits_permitted_guard0
  have hz0 : ¬tasks.val.length = 0 := by have := h.given_2; omega
  have link0 : Leads s fun w0 =>
      (Settled.Before tasks last w0 ∧ WroteAll [5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5] [(s.get 2#5 + 12#32, 4), (s.get 2#5 + 60#32, 4)] s w0 ∧ w0.get 2#5 = s.get 2#5 ∧ w0.get 1#5 = s.get 1#5 ∧ w0.get 10#5 = s.get 10#5 ∧ w0.get 18#5 = s.get 18#5 ∧ w0.get 19#5 = s.get 19#5 ∧ w0.get 20#5 = s.get 20#5 ∧ w0.get 23#5 = s.get 23#5 ∧ w0.get 27#5 = s.get 27#5 ∧ w0.word (s.get 2#5 + 72#32) = s.word (s.get 2#5 + 72#32)) := by
    walk_all 0x80004e26#32
    all_goals (
      subst_vars
      first
      | (refine Leads.here ⟨⟨by is_loaded, by tidy, ?_, ?_, ?_, ?_⟩, by wrote_since_all hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
         · first
           | ((try clear hsettled_r0); (first | (tidy; done) | (have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac) | (tidy; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE settled_r0")
           | ((first
               | (tidy; done)
               | (tidy; exact h.settled_r0)
               | (tidy; simp only [Slice.len_val]; exact h.settled_r0)
               | (tidy; simp only [Slice.len_val]; done)
               | exact Steps.of_eq h.settled_r0 (by tidy) (by tidy) rfl); trace "BOUND settled_r0")
         · first
           | ((try clear hgiven_2); (first | (tidy; done) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE given_2")
           | ((first
               | (tidy; done)
               | (tidy; exact h.given_2)
               | (tidy; simp only [Slice.len_val]; exact h.given_2)
               | (tidy; simp only [Slice.len_val]; done)
               | exact Steps.of_eq h.given_2 (by tidy) (by tidy) rfl); trace "BOUND given_2")
         · (have := hz0; omega)
         · intro j hj
           have e := h.settled_table j hj
           by_cases hj0 : j = 0 <;> simp only [hj0, ↓reduceIte] at e ⊢
           · exact e.kept (Kept.of_eq (WroteIn.kept (rs := [5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5]) (WroteAll.within (by wrote_since_all hc) hin) h.apart_settled_table0) (by bv_omega)) (by tidy) rfl
           · exact e.kept (Kept.of_eq (WroteIn.kept (rs := [5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5]) (WroteAll.within (by wrote_since_all hc) hin) h.apart_settled_table1) (by bv_omega)) (by tidy) rfl
         · tidy
         · tidy
         · tidy
         · tidy
         · tidy
         · tidy
         · tidy
         · tidy
         · tidy)
      | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
  refine returns_after link0 fun w0 hl0 => ?_
  obtain ⟨hb0, hcw0, hf0_0, hf0_1, hf0_2, hf0_3, hf0_4, hf0_5, hf0_6, hf0_7, hf0_8⟩ := hl0
  refine returns_then (Settled.called tasks last w0 hb0) fun b u0 hq0 => ?_
  obtain ⟨hpc0, hw0, hv0⟩ := hq0
  try obtain ⟨hv0, ht0⟩ := hv0
  have hc0 : WroteAll [5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5] [(s.get 2#5 + 12#32, 4), (s.get 2#5 + 60#32, 4)] s u0 := WroteAll.then (zs := [5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5]) hcw0 (hw0.all _) (by decide) (by decide)
  have hload0 : Loaded u0.mem entry code := hw0.1 ▸ hb0.loaded
  have hk0_0 : u0.get 2#5 = s.get 2#5 := (hw0.get (by decide)).trans hf0_0
  have hk0_1 : u0.get 1#5 = s.get 1#5 := (hw0.get (by decide)).trans hf0_1
  have hk0_3 : u0.get 18#5 = s.get 18#5 := (hw0.get (by decide)).trans hf0_3
  have hk0_4 : u0.get 19#5 = s.get 19#5 := (hw0.get (by decide)).trans hf0_4
  have hk0_5 : u0.get 20#5 = s.get 20#5 := (hw0.get (by decide)).trans hf0_5
  have hk0_6 : u0.get 23#5 = s.get 23#5 := (hw0.get (by decide)).trans hf0_6
  have hk0_7 : u0.get 27#5 = s.get 27#5 := (hw0.get (by decide)).trans hf0_7
  have hk0_8 : u0.word (s.get 2#5 + 72#32) = s.word (s.get 2#5 + 72#32) := (hw0.word _).trans hf0_8
  cases b
  · try simp only [Bool.false_eq_true, ↓reduceIte] at hv0 ⊢
    refine Gen.Returns.ok_iff.mpr ?_
    walk_all 0x80005016#32, 0x80004f86#32
    all_goals (
      subst_vars
      first
      | (refine Leads.here (show Back s false _ from ⟨?_, by wrote_since_all hc0⟩)
         first | (tidy; done) | (tidy; exact hv0) | (tidy; rw [ht0]; exact hv0) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
      | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
  · try simp only [↓reduceIte] at hv0 ⊢
    have hz1 : ¬tasks.val.length = 0 := by have := h.given_2; omega
    have link1 : Leads u0 fun w1 =>
        (Waits_permitted.Before tasks channels w1 ∧ WroteAll [5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5] [(s.get 2#5 + 12#32, 4), (s.get 2#5 + 60#32, 4)] s w1 ∧ w1.get 2#5 = s.get 2#5 ∧ w1.get 1#5 = s.get 1#5 ∧ w1.get 18#5 = s.get 18#5 ∧ w1.get 19#5 = s.get 19#5 ∧ w1.get 20#5 = s.get 20#5 ∧ w1.get 23#5 = s.get 23#5 ∧ w1.get 27#5 = s.get 27#5 ∧ w1.word (s.get 2#5 + 72#32) = s.word (s.get 2#5 + 72#32)) := by
      walk_all 0x80004ea0#32
      all_goals (
        subst_vars
        first
        | (refine Leads.here ⟨⟨by is_loaded, by tidy, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wrote_since_all hc0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
           · first
             | ((try clear hgiven_2); (first | (tidy; done) | (tidy; exact hv0) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE given_2")
             | ((first
                 | (tidy; done)
                 | (tidy; exact h.given_2)
                 | (tidy; simp only [Slice.len_val]; exact h.given_2)
                 | (tidy; simp only [Slice.len_val]; done)
                 | exact Steps.of_eq h.given_2 (by tidy) (by tidy) rfl); trace "BOUND given_2")
           · (have := hz1; omega)
           · first | (tidy; done) | (tidy; exact hv0) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))
           · first | (tidy; done) | (tidy; exact hv0) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))
           · intro j hj
             have e := h.waits_permitted_table j hj
             by_cases hj0 : j = 0 <;> simp only [hj0, ↓reduceIte] at e ⊢
             · exact e.kept (Kept.of_eq (WroteIn.kept (rs := [5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5]) (WroteAll.within (by wrote_since_all hc0) hin) h.apart_settled_table0) (by bv_omega)) (by tidy) rfl
             · exact e.kept (Kept.of_eq (WroteIn.kept (rs := [5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5]) (WroteAll.within (by wrote_since_all hc0) hin) h.apart_settled_table1) (by bv_omega)) (by tidy) rfl
           · first
             | ((try clear hwaits_permitted_inner_more); (first | (tidy; done) | (tidy; exact hv0) | (have := h.settled_r0; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE waits_permitted_inner_more")
             | ((first
                 | (tidy; done)
                 | (tidy; exact h.waits_permitted_inner_more)
                 | (tidy; simp only [Slice.len_val]; exact h.waits_permitted_inner_more)
                 | (tidy; simp only [Slice.len_val]; done)
                 | exact Steps.of_eq h.waits_permitted_inner_more (by tidy) (by tidy) rfl); trace "BOUND waits_permitted_inner_more")
           · first
             | ((try clear hwaits_permitted_inner_rest); (first | (tidy; done) | (tidy; exact hv0) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE waits_permitted_inner_rest")
             | ((first
                 | (tidy; done)
                 | (tidy; exact h.waits_permitted_inner_rest)
                 | (tidy; simp only [Slice.len_val]; exact h.waits_permitted_inner_rest)
                 | (tidy; simp only [Slice.len_val]; done)
                 | exact Steps.of_eq h.waits_permitted_inner_rest (by tidy) (by tidy) rfl); trace "BOUND waits_permitted_inner_rest")
           · intro j hj
             exact (h.waits_permitted_inner_table j hj).kept (Kept.of_eq (WroteIn.kept (rs := [5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5]) (WroteAll.within (by wrote_since_all hc0) hin) (Apart.row h.apart_waits_permitted_inner_table (by omega))) (by bv_omega)) (by tidy) rfl
           · first
             | ((try clear hwaits_permitted_guard0); (first | (tidy; done) | (tidy; exact hv0) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE waits_permitted_guard0")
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
           · tidy)
        | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
    refine returns_after link1 fun w1 hl1 => ?_
    obtain ⟨hb1, hcw1, hf1_0, hf1_1, hf1_2, hf1_3, hf1_4, hf1_5, hf1_6, hf1_7⟩ := hl1
    refine returns_then (Waits_permitted.called tasks channels w1 hb1) fun b1 u1 hq1 => ?_
    obtain ⟨hpc1, hw1, hv1⟩ := hq1
    try obtain ⟨hv1, ht1⟩ := hv1
    have hc1 : WroteAll [5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5] [(s.get 2#5 + 12#32, 4), (s.get 2#5 + 60#32, 4)] s u1 := WroteAll.then (zs := [5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5]) hcw1 (hw1.all _) (by decide) (by decide)
    have hload1 : Loaded u1.mem entry code := hw1.1 ▸ hb1.loaded
    have hk1_0 : u1.get 2#5 = s.get 2#5 := (hw1.get (by decide)).trans hf1_0
    have hk1_1 : u1.get 1#5 = s.get 1#5 := (hw1.get (by decide)).trans hf1_1
    have hk1_2 : u1.get 18#5 = s.get 18#5 := (hw1.get (by decide)).trans hf1_2
    have hk1_3 : u1.get 19#5 = s.get 19#5 := (hw1.get (by decide)).trans hf1_3
    have hk1_4 : u1.get 20#5 = s.get 20#5 := (hw1.get (by decide)).trans hf1_4
    have hk1_5 : u1.get 23#5 = s.get 23#5 := (hw1.get (by decide)).trans hf1_5
    have hk1_6 : u1.get 27#5 = s.get 27#5 := (hw1.get (by decide)).trans hf1_6
    have hk1_7 : u1.word (s.get 2#5 + 72#32) = s.word (s.get 2#5 + 72#32) := (hw1.word _).trans hf1_7
    cases b1
    · try simp only [Bool.false_eq_true, ↓reduceIte] at hv1 ⊢
      refine Gen.Returns.ok_iff.mpr ?_
      walk_all 0x80005016#32, 0x80004f86#32
      all_goals (
        subst_vars
        first
        | (refine Leads.here (show Back s false _ from ⟨?_, by wrote_since_all hc1⟩)
           first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
        | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
    · try simp only [↓reduceIte] at hv1 ⊢
      have hz2 : ¬tasks.val.length = 0 := by have := h.given_2; omega
      have link2 : Leads u1 fun w2 =>
          (Attentive.Before tasks w2 ∧ WroteAll [5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5] [(s.get 2#5 + 12#32, 4), (s.get 2#5 + 60#32, 4)] s w2 ∧ w2.get 2#5 = s.get 2#5 ∧ w2.get 1#5 = s.get 1#5 ∧ w2.get 18#5 = s.get 18#5 ∧ w2.get 19#5 = s.get 19#5 ∧ w2.get 20#5 = s.get 20#5 ∧ w2.get 23#5 = s.get 23#5 ∧ w2.get 27#5 = s.get 27#5 ∧ w2.word (s.get 2#5 + 72#32) = s.word (s.get 2#5 + 72#32)) := by
        walk_all 0x80004ef2#32
        all_goals (
          subst_vars
          first
          | (refine Leads.here ⟨⟨by is_loaded, by tidy, ?_, ?_, ?_⟩, by wrote_since_all hc1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
             · first
               | ((try clear hattentive_rest); (first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE attentive_rest")
               | ((first
                   | (tidy; done)
                   | (tidy; exact h.attentive_rest)
                   | (tidy; simp only [Slice.len_val]; exact h.attentive_rest)
                   | (tidy; simp only [Slice.len_val]; done)
                   | exact Steps.of_eq h.attentive_rest (by tidy) (by tidy) rfl); trace "BOUND attentive_rest")
             · (have := hz2; omega)
             · intro j hj
               exact (h.attentive_table j hj).kept (Kept.of_eq (WroteIn.kept (rs := [5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5]) (WroteAll.within (by wrote_since_all hc1) hin) (Apart.row h.apart_attentive_table (by omega))) (by bv_omega)) (by tidy) rfl
             · tidy
             · tidy
             · tidy
             · tidy
             · tidy
             · tidy
             · tidy
             · tidy)
          | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
      refine returns_after link2 fun w2 hl2 => ?_
      obtain ⟨hb2, hcw2, hf2_0, hf2_1, hf2_2, hf2_3, hf2_4, hf2_5, hf2_6, hf2_7⟩ := hl2
      refine returns_then (Attentive.called tasks w2 hb2) fun b2 u2 hq2 => ?_
      obtain ⟨hpc2, hw2, hv2⟩ := hq2
      try obtain ⟨hv2, ht2⟩ := hv2
      have hc2 : WroteAll [5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5] [(s.get 2#5 + 12#32, 4), (s.get 2#5 + 60#32, 4)] s u2 := WroteAll.then (zs := [5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5]) hcw2 (hw2.all _) (by decide) (by decide)
      have hload2 : Loaded u2.mem entry code := hw2.1 ▸ hb2.loaded
      have hk2_0 : u2.get 2#5 = s.get 2#5 := (hw2.get (by decide)).trans hf2_0
      have hk2_1 : u2.get 1#5 = s.get 1#5 := (hw2.get (by decide)).trans hf2_1
      have hk2_2 : u2.get 18#5 = s.get 18#5 := (hw2.get (by decide)).trans hf2_2
      have hk2_3 : u2.get 19#5 = s.get 19#5 := (hw2.get (by decide)).trans hf2_3
      have hk2_4 : u2.get 20#5 = s.get 20#5 := (hw2.get (by decide)).trans hf2_4
      have hk2_5 : u2.get 23#5 = s.get 23#5 := (hw2.get (by decide)).trans hf2_5
      have hk2_6 : u2.get 27#5 = s.get 27#5 := (hw2.get (by decide)).trans hf2_6
      have hk2_7 : u2.word (s.get 2#5 + 72#32) = s.word (s.get 2#5 + 72#32) := (hw2.word _).trans hf2_7
      cases b2
      · try simp only [Bool.false_eq_true, ↓reduceIte] at hv2 ⊢
        refine Gen.Returns.ok_iff.mpr ?_
        walk_all 0x80005016#32, 0x80004f86#32
        all_goals (
          subst_vars
          first
          | (refine Leads.here (show Back s false _ from ⟨?_, by wrote_since_all hc2⟩)
             first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rw [ht2]; exact hv2) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
          | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
      · try simp only [↓reduceIte] at hv2 ⊢
        have hz3 : ¬tasks.val.length = 0 := by have := h.given_2; omega
        have link3 : Leads u2 fun w3 =>
            (Most_urgent.Before tasks none w3 ∧ WroteAll [5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5] [(s.get 2#5 + 12#32, 4), (s.get 2#5 + 60#32, 4)] s w3 ∧ w3.get 2#5 = s.get 2#5 ∧ w3.get 1#5 = s.get 1#5 ∧ w3.get 18#5 = s.get 18#5 ∧ w3.get 19#5 = s.get 19#5 ∧ w3.get 20#5 = s.get 20#5 ∧ w3.get 23#5 = s.get 23#5 ∧ w3.get 27#5 = s.get 27#5 ∧ w3.word (s.get 2#5 + 72#32) = s.word (s.get 2#5 + 72#32)) := by
          walk_all 0x80004f2a#32
          all_goals (
            subst_vars
            first
            | (refine Leads.here ⟨⟨by is_loaded, by tidy, ?_, ?_, ?_, ?_, ?_, ?_⟩, by wrote_since_all hc2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
               · first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))
               · first
                 | ((try clear hgiven_2); (first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; first | bv_omega | omega | scalar_tac) | (tidy; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (tidy; simp only [Slice.len_val] at *; done) | (tidy; simp only [Slice.len_val] at *; have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; first | assumption | bv_omega | omega) | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done)) | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega))); trace "FREE given_2")
                 | ((first
                     | (tidy; done)
                     | (tidy; exact h.given_2)
                     | (tidy; simp only [Slice.len_val]; exact h.given_2)
                     | (tidy; simp only [Slice.len_val]; done)
                     | exact Steps.of_eq h.given_2 (by tidy) (by tidy) rfl); trace "BOUND given_2")
               · (have := hz3; omega)
               · intro j hj
                 have e := h.most_urgent_table j hj
                 by_cases hj0 : j = 0 <;> simp only [hj0, ↓reduceIte] at e ⊢
                 · exact e.kept (Kept.of_eq (WroteIn.kept (rs := [5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5]) (WroteAll.within (by wrote_since_all hc2) hin) h.apart_settled_table0) (by bv_omega)) (by tidy) rfl
                 · exact e.kept (Kept.of_eq (WroteIn.kept (rs := [5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5]) (WroteAll.within (by wrote_since_all hc2) hin) h.apart_settled_table1) (by bv_omega)) (by tidy) rfl
               · intro hj
                 exact (h.most_urgent_all0 hj).kept (Kept.of_eq (WroteIn.kept (rs := [5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5]) (WroteAll.within (by wrote_since_all hc2) hin) h.apart_settled_table0) (by bv_omega)) (by tidy) rfl
               · intro hj
                 exact (h.most_urgent_all1 hj).kept (Kept.of_eq (WroteIn.kept (rs := [5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5]) (WroteAll.within (by wrote_since_all hc2) hin) h.apart_most_urgent_all1) (by bv_omega)) (by tidy) rfl
               · tidy
               · tidy
               · tidy
               · tidy
               · tidy
               · tidy
               · tidy
               · tidy)
            | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
        refine returns_after link3 fun w3 hl3 => ?_
        obtain ⟨hb3, hcw3, hf3_0, hf3_1, hf3_2, hf3_3, hf3_4, hf3_5, hf3_6, hf3_7⟩ := hl3
        refine returns_then (Most_urgent.called tasks none w3 hb3) fun o u3 hq3 => ?_
        obtain ⟨hpc3, hw3, hv3⟩ := hq3
        try obtain ⟨hv3, ht3⟩ := hv3
        have hc3 : WroteAll [5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5] [(s.get 2#5 + 12#32, 4), (s.get 2#5 + 60#32, 4)] s u3 := WroteAll.then (zs := [5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5]) hcw3 (hw3.all _) (by decide) (by decide)
        have hload3 : Loaded u3.mem entry code := hw3.1 ▸ hb3.loaded
        have hk3_0 : u3.get 2#5 = s.get 2#5 := (hw3.get (by decide)).trans hf3_0
        have hk3_1 : u3.get 1#5 = s.get 1#5 := (hw3.get (by decide)).trans hf3_1
        have hk3_2 : u3.get 18#5 = s.get 18#5 := (hw3.get (by decide)).trans hf3_2
        have hk3_3 : u3.get 19#5 = s.get 19#5 := (hw3.get (by decide)).trans hf3_3
        have hk3_4 : u3.get 20#5 = s.get 20#5 := (hw3.get (by decide)).trans hf3_4
        have hk3_5 : u3.get 23#5 = s.get 23#5 := (hw3.get (by decide)).trans hf3_5
        have hk3_6 : u3.get 27#5 = s.get 27#5 := (hw3.get (by decide)).trans hf3_6
        have hk3_7 : u3.word (s.get 2#5 + 72#32) = s.word (s.get 2#5 + 72#32) := (hw3.word _).trans hf3_7
        rcases o with _ | next
        · try simp only [Most_urgent.Kept] at hv3
          try dsimp only
          refine Gen.Returns.ok_iff.mpr ?_
          walk_all 0x80005016#32, 0x80004f86#32
          all_goals (
            subst_vars
            first
            | (refine Leads.here (show Back s false _ from ⟨?_, by wrote_since_all hc3⟩)
               first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (tidy; exact hv3) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rw [ht2]; exact hv2) | (tidy; rw [ht3]; exact hv3) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
            | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))
        · try simp only [Most_urgent.Kept] at hv3
          try obtain ⟨hv3, ht3, hn3⟩ := hv3
          try dsimp only
          refine Gen.Returns.ok_iff.mpr ?_
          walk_all 0x80005016#32, 0x80004f86#32
          all_goals (
            subst_vars
            first
            | (refine Leads.here (show Back s (tid = next) _ from ⟨?_, by wrote_since_all hc3⟩)
               first | (tidy; done) | (tidy; exact hv0) | (tidy; exact hv1) | (tidy; exact hv2) | (tidy; exact hv3) | (tidy; rw [ht0]; exact hv0) | (tidy; rw [ht1]; exact hv1) | (tidy; rw [ht2]; exact hv2) | (tidy; rw [ht3]; exact hv3) | (tidy; rfl) | (tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; split_ifs <;> first | decide | (exfalso; bv_omega)) | (simp; done) | (tidy; scalar_tac) | (tidy; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide] at *; (try split_ifs at *) <;> (try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega) | (have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; first | bv_omega | omega | scalar_tac))
            | (exfalso; (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); have := h.settled_r0; have := h.waits_permitted_inner_more; have := h.waits_permitted_guard0; have := h.given_0; have := h.given_1; have := h.given_2; have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega))

section
open DeRTOS.Spec DeRTOS.Proofs

/-- With what is proven of the source (`consistent_spec`). -/
theorem computes (tasks : Slice task.Task) (channels : Slice config.Channel) (tid : Std.Usize) (last : Std.U64) (s : State) (h : Before tasks channels tid last s) :
    kernel.consistent tasks channels (some tid) last ⦃ r =>
      (r = true ↔ Consistent tasks.val channels.val (answer (some tid)) last.val) ∧ Leads s (Back s r) ⦄ :=
  meets (DeRTOS.Proofs.consistent_spec tasks channels (some tid) last) (returns tasks channels tid last s h)

end

#print axioms computes

end MC.Find.KernelTrap.InlineConsistentSomeTid
