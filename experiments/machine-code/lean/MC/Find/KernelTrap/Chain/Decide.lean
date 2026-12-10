import MC.Find.KernelTrap.Before.Wake_expired
import MC.Find.KernelTrap.Before.Most_urgent4
import MC.Find.KernelTrap.Before.Next_deadline
import MC.Find.Chain
import DeRTOS.Proofs.Kernel

/-!
# From 0x80005782 to 0x80005886, against a part of `kernel.decide`

Written by `tools/straight.py`. The calls of `kernel.decide` from
`timer.wake_expired` to `timer.next_deadline` are the stretches `Wake_expired`, `Most_urgent4`, `Next_deadline` and the code
between them. The first one changes the table; what it leaves in memory
is the table that the model's function returns, with every field of an
entry, and that is what the later ones read.
-/

open MC MC.Image.KernelTrap
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.KernelTrap.ChainDecide

/-- The calls from `timer.wake_expired` to `timer.next_deadline`, as the model has them. -/
def part (tasks1 : Slice Task) (now : U64) : Result ((Slice Task) × (Option Usize) × (Option U64)) := do
  let tasks2 ← timer.wake_expired tasks1 now
  let run ← sched.pick_next tasks2
  let due ← timer.next_deadline tasks2
  ok (tasks2, run, due)

/-- The model's function is what comes before these calls, the calls,
and what comes after them. -/
theorem decide_eq (tasks : Slice task.Task) (channels : Slice config.Channel) (signals : Slice config.Signal) (interrupts : Slice config.Interrupt) (sleeps : Slice config.SleepState) (event : kernel.Event) (now : Std.U64) :
    kernel.decide tasks channels signals interrupts sleeps event now = (do
      let (effect, tasks1) ← kernel.apply tasks channels signals interrupts event
      let (tasks2, run, due) ← part tasks1 now
      match run with
      | none =>
        let (sleep, wake_at) ← idle.rest tasks2 interrupts sleeps due now
        ok ({ run := none, wake_at, sleep, effect }, tasks2)
      | some _ =>
        ok ({ run, wake_at := due, sleep := (some 0#usize), effect }, tasks2)) := by
  unfold kernel.decide part
  first | rfl | (simp only [bind_assoc_eq, bind_ok, bind_tc_ok]; done) | (simp only [bind_assoc_eq, bind_ok, bind_tc_ok]; rfl) | (simp; done) | (simp; rfl)

/-- At 0x80005782: what the first stretch asks for, and that the code
lies apart from what the code between the stretches stores. -/
structure Before (tasks1 : Slice Task) (now : U64) (s : State) : Prop where
  first : Wake_expired.Before now tasks1 s
  clear68 : Apart entry code.size (s.get 2#5 + 68#32) 4

/-- Behind the last stretch: every result where its stretch leaves it,
and of the state `s0` at 0x80005782 the memory outside the table
and the words stored between and every register that nothing on the way writes. -/
def Behind (s0 : State) (r : (Slice Task) × (Option Usize) × (Option U64)) (s : State) : Prop :=
  s.pc = 0x80005886#32 ∧ WroteAll [8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 18#5, 20#5, 23#5, 27#5] [((s0.get 21#5 - 80#32), 160), (s0.get 2#5 + 68#32, 4)] s0 s ∧
  Wake_expired.Whole s r.1 ∧
  Most_urgent4.Kept (s.get 18#5) (s.get 23#5) r.2.1 ∧
  Next_deadline.Kept (s.get 13#5) (s.get 27#5) (s.get 20#5) r.2.2

theorem to_most_urgent4 {s : State} {p : Word} {t : Task} (h : Wake_expired.Entry s p t) : Most_urgent4.Entry s p t := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_⟩ <;> first
    | assumption
    | (rcases hst : t.state with _ | x1 | _ | (_ | x2) | x3 | x4 <;> simp only [hst, Wake_expired.Told, Most_urgent4.Told] at h0 ⊢ <;> exact h0)

theorem to_next_deadline {s : State} {p : Word} {t : Task} (h : Wake_expired.Entry s p t) : Next_deadline.Entry s p t := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_⟩ <;> first
    | assumption
    | (rcases hst : t.state with _ | x1 | _ | (_ | x2) | x3 | x4 <;> simp only [hst, Wake_expired.Told, Next_deadline.Told] at h0 ⊢ <;> exact h0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
/-- Where the calls return values, the machine gets from 0x80005782
to 0x80005886 with them. -/
theorem chain (tasks1 : Slice Task) (now : U64) (s : State) (h : Before tasks1 now s) :
    Gen.Returns (part tasks1 now) fun r => Leads s (Behind s r) := by
  unfold part
  first | have hf_r0 := h.first.r0 rfl | have hf_r0 := h.first.r0
  first | have hf_count := h.first.count rfl | have hf_count := h.first.count
  first | have hf_more := h.first.more rfl | have hf_more := h.first.more
  first | have hf_near := h.first.near rfl | have hf_near := h.first.near
  first | have hf_here := h.first.here rfl | have hf_here := h.first.here
  have hclear68 := h.clear68
  refine Gen.Returns.bind (returns_of_spec (Wake_expired.computes now tasks1 s h.first)) fun tasks2 h0 => ?_
  obtain ⟨hspec0, hl0⟩ := h0
  have hlen0 : tasks2.val.length = tasks1.val.length := by simp [hspec0]
  refine returns_after hl0 fun u0 hq0 => ?_
  obtain ⟨hpc_u0, hw0, hall0⟩ := hq0
  have hg_u0_2 : u0.get 2#5 = s.get 2#5 := hw0.get (by decide)
  have hg_u0_21 : u0.get 21#5 = s.get 21#5 := hw0.get (by decide)
  have hg_u0_25 : u0.get 25#5 = s.get 25#5 := hw0.get (by decide)
  have hg_u0_26 : u0.get 26#5 = s.get 26#5 := hw0.get (by decide)
  have hload_u0 : Loaded u0.mem entry code := h.first.loaded.wrote_in hw0 h.first.clear
  have he0_u0 : Wake_expired.Entry u0 (u0.get 21#5 - 80#32) (tasks2.val[0]'(by omega)) := hall0.1 (by omega)
  have he1_u0 : Wake_expired.Entry u0 (u0.get 21#5) (tasks2.val[1]'(by omega)) := hall0.2 (by omega)
  have hs_u0 : WroteAll [] [(s.get 2#5 + 68#32, 4)] u0 u0 := WroteAll.none _ _ _
  have hb1 : Most_urgent4.Before tasks2 none u0 := by
    refine ⟨hload_u0, hpc_u0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · first | rfl | assumption | omega | ((try simp only [hg_u0_2, hg_u0_21, hg_u0_25, hg_u0_26]); first | assumption | bv_omega | omega)
    · first | rfl | assumption | omega | ((try simp only [hg_u0_2, hg_u0_21, hg_u0_25, hg_u0_26]); first | assumption | bv_omega | omega)
    · first | rfl | assumption | omega | ((try simp only [hg_u0_2, hg_u0_21, hg_u0_25, hg_u0_26]); first | assumption | bv_omega | omega)
    · first
      | (intro j hj
         rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> first | (refine (to_most_urgent4 he0_u0).of_word (fun _ => rfl) rfl ?_ rfl; (first | rfl | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_21, hg_u0_25, hg_u0_26]); first | done | bv_omega))) | (refine (to_most_urgent4 he1_u0).of_word (fun _ => rfl) rfl ?_ rfl; (first | rfl | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_21, hg_u0_25, hg_u0_26]); first | done | bv_omega))))
      | (intro _
         first | (refine (to_most_urgent4 he0_u0).of_word (fun _ => rfl) rfl ?_ rfl; (first | rfl | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_21, hg_u0_25, hg_u0_26]); first | done | bv_omega))) | (refine (to_most_urgent4 he1_u0).of_word (fun _ => rfl) rfl ?_ rfl; (first | rfl | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_21, hg_u0_25, hg_u0_26]); first | done | bv_omega))))
    · first
      | (intro j hj
         rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> first | (refine (to_most_urgent4 he0_u0).of_word (fun _ => rfl) rfl ?_ rfl; (first | rfl | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_21, hg_u0_25, hg_u0_26]); first | done | bv_omega))) | (refine (to_most_urgent4 he1_u0).of_word (fun _ => rfl) rfl ?_ rfl; (first | rfl | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_21, hg_u0_25, hg_u0_26]); first | done | bv_omega))))
      | (intro _
         first | (refine (to_most_urgent4 he0_u0).of_word (fun _ => rfl) rfl ?_ rfl; (first | rfl | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_21, hg_u0_25, hg_u0_26]); first | done | bv_omega))) | (refine (to_most_urgent4 he1_u0).of_word (fun _ => rfl) rfl ?_ rfl; (first | rfl | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_21, hg_u0_25, hg_u0_26]); first | done | bv_omega))))
    · first
      | (intro j hj
         rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> first | (refine (to_most_urgent4 he0_u0).of_word (fun _ => rfl) rfl ?_ rfl; (first | rfl | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_21, hg_u0_25, hg_u0_26]); first | done | bv_omega))) | (refine (to_most_urgent4 he1_u0).of_word (fun _ => rfl) rfl ?_ rfl; (first | rfl | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_21, hg_u0_25, hg_u0_26]); first | done | bv_omega))))
      | (intro _
         first | (refine (to_most_urgent4 he0_u0).of_word (fun _ => rfl) rfl ?_ rfl; (first | rfl | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_21, hg_u0_25, hg_u0_26]); first | done | bv_omega))) | (refine (to_most_urgent4 he1_u0).of_word (fun _ => rfl) rfl ?_ rfl; (first | rfl | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_21, hg_u0_25, hg_u0_26]); first | done | bv_omega))))
  unfold sched.pick_next
  refine returns_then (Most_urgent4.called tasks2 none u0 hb1) fun run u1 hq1 => ?_
  obtain ⟨hpc_u1, hw1, hk1_u1⟩ := hq1
  have hload_u1 : Loaded u1.mem entry code := hw1.1 ▸ hload_u0
  have hs_u1 : WroteAll [10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 18#5, 23#5] [(s.get 2#5 + 68#32, 4)] u0 u1 :=
    WroteAll.then (zs := [10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 18#5, 23#5]) hs_u0 (hw1.all _) (by decide) (by decide)
  have hg_u1_2 : u1.get 2#5 = s.get 2#5 := (hw1.get (by decide)).trans hg_u0_2
  have hg_u1_21 : u1.get 21#5 = s.get 21#5 := (hw1.get (by decide)).trans hg_u0_21
  have hg_u1_25 : u1.get 25#5 = s.get 25#5 := (hw1.get (by decide)).trans hg_u0_25
  have hg_u1_26 : u1.get 26#5 = s.get 26#5 := (hw1.get (by decide)).trans hg_u0_26
  have he0_u1 : Wake_expired.Entry u1 (u0.get 21#5 - 80#32) (tasks2.val[0]'(by omega)) :=
    he0_u0.near fun d hd => hs_u1.word _ (by outside_all)
  have he1_u1 : Wake_expired.Entry u1 (u0.get 21#5) (tasks2.val[1]'(by omega)) :=
    he1_u0.near fun d hd => hs_u1.word _ (by outside_all)
  have link2 : Leads u1 fun w => w.pc = 0x80005828#32 ∧ Loaded w.mem entry code ∧
      WroteAll [] [(s.get 2#5 + 68#32, 4)] u1 w := by
    walk_to 0x80005828#32
    subst_vars
    refine Leads.here ⟨by tidy, by is_loaded, ?_⟩
    (repeat (with_reducible first | refine WroteAll.jump ?_ _ | refine WroteAll.set ?_ (by decide) _ | refine WroteAll.put ?_ _ _ (a := s.get 2#5 + 68#32) (n := 4) (by simp) ?_))
    all_goals first | exact WroteAll.none _ _ _ | (tidy; bv_omega) | ((try simp only [hg_u0_2, hg_u0_21, hg_u0_25, hg_u0_26, hg_u1_2, hg_u1_21, hg_u1_25, hg_u1_26]); bv_omega)
  refine returns_after link2 fun w2 hl2 => ?_
  obtain ⟨hpc_w2, hload_w2, hcw2⟩ := hl2
  have hs_w2 : WroteAll [10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 18#5, 23#5] [(s.get 2#5 + 68#32, 4)] u0 w2 :=
    WroteAll.then (zs := [10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 18#5, 23#5]) hs_u1 hcw2 (by decide) (by decide)
  have hg_w2_2 : w2.get 2#5 = s.get 2#5 := (hcw2.get (by decide)).trans hg_u1_2
  have hg_w2_21 : w2.get 21#5 = s.get 21#5 := (hcw2.get (by decide)).trans hg_u1_21
  have hg_w2_25 : w2.get 25#5 = s.get 25#5 := (hcw2.get (by decide)).trans hg_u1_25
  have hg_w2_26 : w2.get 26#5 = s.get 26#5 := (hcw2.get (by decide)).trans hg_u1_26
  have he0_w2 : Wake_expired.Entry w2 (u0.get 21#5 - 80#32) (tasks2.val[0]'(by omega)) :=
    he0_u0.near fun d hd => hs_w2.word _ (by outside_all)
  have he1_w2 : Wake_expired.Entry w2 (u0.get 21#5) (tasks2.val[1]'(by omega)) :=
    he1_u0.near fun d hd => hs_w2.word _ (by outside_all)
  have hk1_w2 : Most_urgent4.Kept (w2.get 18#5) (w2.get 23#5) run := by
    rw [hcw2.get (by decide), hcw2.get (by decide)]
    exact hk1_u1
  have hb2 : Next_deadline.Before tasks2 w2 := by
    refine ⟨hload_w2, hpc_w2, ?_, ?_, ?_⟩
    · first | rfl | assumption | omega | ((try simp only [hg_u0_2, hg_u0_21, hg_u0_25, hg_u0_26, hg_u1_2, hg_u1_21, hg_u1_25, hg_u1_26, hg_w2_2, hg_w2_21, hg_w2_25, hg_w2_26]); first | assumption | bv_omega | omega)
    · first | rfl | assumption | omega | ((try simp only [hg_u0_2, hg_u0_21, hg_u0_25, hg_u0_26, hg_u1_2, hg_u1_21, hg_u1_25, hg_u1_26, hg_w2_2, hg_w2_21, hg_w2_25, hg_w2_26]); first | assumption | bv_omega | omega)
    · first
      | (intro j hj
         rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> first | (refine (to_next_deadline he0_w2).of_word (fun _ => rfl) rfl ?_ rfl; (first | rfl | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_21, hg_u0_25, hg_u0_26, hg_u1_2, hg_u1_21, hg_u1_25, hg_u1_26, hg_w2_2, hg_w2_21, hg_w2_25, hg_w2_26]); first | done | bv_omega))) | (refine (to_next_deadline he1_w2).of_word (fun _ => rfl) rfl ?_ rfl; (first | rfl | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_21, hg_u0_25, hg_u0_26, hg_u1_2, hg_u1_21, hg_u1_25, hg_u1_26, hg_w2_2, hg_w2_21, hg_w2_25, hg_w2_26]); first | done | bv_omega))))
      | (intro _
         first | (refine (to_next_deadline he0_w2).of_word (fun _ => rfl) rfl ?_ rfl; (first | rfl | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_21, hg_u0_25, hg_u0_26, hg_u1_2, hg_u1_21, hg_u1_25, hg_u1_26, hg_w2_2, hg_w2_21, hg_w2_25, hg_w2_26]); first | done | bv_omega))) | (refine (to_next_deadline he1_w2).of_word (fun _ => rfl) rfl ?_ rfl; (first | rfl | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_21, hg_u0_25, hg_u0_26, hg_u1_2, hg_u1_21, hg_u1_25, hg_u1_26, hg_w2_2, hg_w2_21, hg_w2_25, hg_w2_26]); first | done | bv_omega))))
  refine returns_then (Next_deadline.called tasks2 w2 hb2) fun due u2 hq2 => ?_
  obtain ⟨hpc_u2, hw2, hk2_u2⟩ := hq2
  have hload_u2 : Loaded u2.mem entry code := hw2.1 ▸ hload_w2
  have hs_u2 : WroteAll [8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 18#5, 20#5, 23#5, 27#5] [(s.get 2#5 + 68#32, 4)] u0 u2 :=
    WroteAll.then (zs := [8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 18#5, 20#5, 23#5, 27#5]) hs_w2 (hw2.all _) (by decide) (by decide)
  have hg_u2_2 : u2.get 2#5 = s.get 2#5 := (hw2.get (by decide)).trans hg_w2_2
  have hg_u2_21 : u2.get 21#5 = s.get 21#5 := (hw2.get (by decide)).trans hg_w2_21
  have hg_u2_25 : u2.get 25#5 = s.get 25#5 := (hw2.get (by decide)).trans hg_w2_25
  have hg_u2_26 : u2.get 26#5 = s.get 26#5 := (hw2.get (by decide)).trans hg_w2_26
  have he0_u2 : Wake_expired.Entry u2 (u0.get 21#5 - 80#32) (tasks2.val[0]'(by omega)) :=
    he0_u0.near fun d hd => hs_u2.word _ (by outside_all)
  have he1_u2 : Wake_expired.Entry u2 (u0.get 21#5) (tasks2.val[1]'(by omega)) :=
    he1_u0.near fun d hd => hs_u2.word _ (by outside_all)
  have hk1_u2 : Most_urgent4.Kept (u2.get 18#5) (u2.get 23#5) run := by
    rw [hw2.get (by decide), hw2.get (by decide)]
    exact hk1_w2
  refine Gen.Returns.ok_iff.mpr (Leads.here ⟨hpc_u2, ?_, ⟨fun _ => ?_, fun _ => ?_⟩, hk1_u2, hk2_u2⟩)
  · exact WroteAll.then (zs := [8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 18#5, 20#5, 23#5, 27#5]) (hw0.all (by simp)) (hs_u2.more (by simp)) (by decide) (by decide)
  · refine he0_u2.at ?_ rfl
    (first | rfl | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_21, hg_u0_25, hg_u0_26, hg_u1_2, hg_u1_21, hg_u1_25, hg_u1_26, hg_w2_2, hg_w2_21, hg_w2_25, hg_w2_26, hg_u2_2, hg_u2_21, hg_u2_25, hg_u2_26]); first | done | bv_omega))
  · refine he1_u2.at ?_ rfl
    (first | rfl | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_21, hg_u0_25, hg_u0_26, hg_u1_2, hg_u1_21, hg_u1_25, hg_u1_26, hg_w2_2, hg_w2_21, hg_w2_25, hg_w2_26, hg_u2_2, hg_u2_21, hg_u2_25, hg_u2_26]); first | done | bv_omega))

#print axioms chain
#print axioms decide_eq

end MC.Find.KernelTrap.ChainDecide
