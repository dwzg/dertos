import MC.Find.IpcTrap.Before.Wake_expired
import MC.Find.IpcTrap.Before.Most_urgent_call4
import MC.Find.IpcTrap.Before.Next_deadline
import MC.Find.Chain
import DeRTOS.Proofs.Kernel

/-!
# From 0x800057a4 to 0x80005872, against a part of `kernel.decide`

Written by `tools/straight.py`. The calls of `kernel.decide` from
`timer.wake_expired` to `timer.next_deadline` are the stretches `Wake_expired`, `Most_urgent_call4`, `Next_deadline` and the code
between them. The first one changes the table; what it leaves in memory
is the table that the model's function returns, with every field of an
entry, and that is what the later ones read.
-/

open MC MC.Image.IpcTrap
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.IpcTrap.ChainDecide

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

/-- At 0x800057a4: what the first stretch asks for, that the code
lies apart from what the code between the stretches stores, and the code of the functions that are called, apart from the table. -/
structure Before (tasks1 : Slice Task) (now : U64) (s : State) : Prop where
  first : Wake_expired.Before now tasks1 s
  code0 : Loaded s.mem MC.Image.IpcUrgent.entry MC.Image.IpcUrgent.code
  apart0 : Apart MC.Image.IpcUrgent.entry MC.Image.IpcUrgent.code.size ((s.get 2#5 + 1280#32) - BitVec.ofNat 32 (80 * tasks1.val.length)) (80 * tasks1.val.length)

/-- Behind the last stretch: every result where its stretch leaves it,
and of the state `s0` at 0x800057a4 the memory outside the table
and every register that nothing on the way writes. -/
def Behind (s0 : State) (r : (Slice Task) × (Option Usize) × (Option U64)) (s : State) : Prop :=
  s.pc = 0x80005872#32 ∧ WroteAll [1#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 21#5, 28#5] [(((s0.get 2#5 + 1280#32) - BitVec.ofNat 32 (80 * r.1.val.length)), (80 * r.1.val.length))] s0 s ∧
  (∀ k (h : k < r.1.val.length), Wake_expired.Entry s ((s0.get 2#5 + 1280#32) - BitVec.ofNat 32 (80 * (r.1.val.length - k))) r.1.val[k]) ∧
  MC.Find.IpcUrgent.Most_urgent.Kept (s.get 10#5) (s.get 5#5) r.2.1 ∧
  Next_deadline.Kept (s.get 6#5) (s.get 18#5) (s.get 21#5) r.2.2

theorem to_most_urgent_call4 {s : State} {p : Word} {t : Task} (h : Wake_expired.Entry s p t) : MC.Find.IpcUrgent.Most_urgent.Entry s (p + 52#32) t := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_⟩ <;> first
    | (with_reducible assumption)
    | (simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at *; with_reducible assumption)
    | (rcases hst : t.state with _ | x1 | _ | (_ | x2) | x3 | x4 <;> simp only [hst, Wake_expired.Told, MC.Find.IpcUrgent.Most_urgent.Told, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at h0 ⊢ <;> exact h0)

theorem to_most_urgent_call4_row {s : State} {p : Word} {t : Task} (h : Wake_expired.Entry s p t) : MC.Find.IpcUrgent.Most_urgent.Row s (p + 4294967272#32) t := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_⟩ <;> first
    | (with_reducible assumption)
    | (simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at *; with_reducible assumption)
    | (rcases hst : t.state with _ | x1 | _ | (_ | x2) | x3 | x4 <;> simp only [hst, Wake_expired.Told, MC.Find.IpcUrgent.Most_urgent.Told, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at h0 ⊢ <;> exact h0)

theorem to_next_deadline {s : State} {p : Word} {t : Task} (h : Wake_expired.Entry s p t) : Next_deadline.Entry s (p + 8#32) t := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_⟩ <;> first
    | (with_reducible assumption)
    | (simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at *; with_reducible assumption)
    | (rcases hst : t.state with _ | x1 | _ | (_ | x2) | x3 | x4 <;> simp only [hst, Wake_expired.Told, Next_deadline.Told, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at h0 ⊢ <;> exact h0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
/-- Where the calls return values, the machine gets from 0x800057a4
to 0x80005872 with them. -/
theorem chain (tasks1 : Slice Task) (now : U64) (s : State) (h : Before tasks1 now s) :
    Gen.Returns (part tasks1 now) fun r => Leads s (Behind s r) := by
  unfold part
  first | have hf_fits := h.first.fits rfl | have hf_fits := h.first.fits
  first | have hf_r0 := h.first.r0 rfl | have hf_r0 := h.first.r0
  first | have hf_rest := h.first.rest rfl | have hf_rest := h.first.rest
  first | have hf_more := h.first.more rfl | have hf_more := h.first.more
  refine Gen.Returns.bind (returns_both (returns_of_spec (Wake_expired.computes now tasks1 s h.first)) (Wake_expired.leaves now tasks1 s h.first)) fun tasks2 h0 => ?_
  obtain ⟨⟨hspec0, -⟩, hl0⟩ := h0
  have hlen0 : tasks2.val.length = tasks1.val.length := by simp [hspec0]
  have hlenN : tasks1.val.length = 5 := by
    have hr := h.first.rest
    unfold Steps at hr
    first | bv_omega | (simp at hr; omega)
  refine returns_after hl0 fun u0 hq0 => ?_
  obtain ⟨⟨hpc_u0, hw0, hall0⟩, hleft0⟩ := hq0
  obtain ⟨hc0_11, hc0_12, hc0_14, hc0_16⟩ := hleft0
  have hg_u0_2 : u0.get 2#5 = s.get 2#5 := hw0.get (by decide)
  have hg_u0_22 : u0.get 22#5 = s.get 22#5 := hw0.get (by decide)
  have hg_u0_26 : u0.get 26#5 = s.get 26#5 := hw0.get (by decide)
  have hload_u0 : Loaded u0.mem entry code := h.first.loaded.wrote_in hw0 (by first | exact h.first.clear | (rw [hlen0]; exact h.first.clear))
  have hcode0_u0 : Loaded u0.mem MC.Image.IpcUrgent.entry MC.Image.IpcUrgent.code := h.code0.wrote_in hw0 (by first | exact h.apart0 | (rw [hlen0]; exact h.apart0))
  have he0_u0 : Wake_expired.Entry u0 (u0.get 11#5 - BitVec.ofNat 32 (80 * (tasks2.val.length - 0))) (tasks2.val[0]'(by omega)) := hall0 0 (by omega)
  have he1_u0 : Wake_expired.Entry u0 (u0.get 11#5 - BitVec.ofNat 32 (80 * (tasks2.val.length - 1))) (tasks2.val[1]'(by omega)) := hall0 1 (by omega)
  have he2_u0 : Wake_expired.Entry u0 (u0.get 11#5 - BitVec.ofNat 32 (80 * (tasks2.val.length - 2))) (tasks2.val[2]'(by omega)) := hall0 2 (by omega)
  have he3_u0 : Wake_expired.Entry u0 (u0.get 11#5 - BitVec.ofNat 32 (80 * (tasks2.val.length - 3))) (tasks2.val[3]'(by omega)) := hall0 3 (by omega)
  have he4_u0 : Wake_expired.Entry u0 (u0.get 11#5 - BitVec.ofNat 32 (80 * (tasks2.val.length - 4))) (tasks2.val[4]'(by omega)) := hall0 4 (by omega)
  have hs_u0 : WroteAll [] [] u0 u0 := WroteAll.none _ _ _
  have hb1 : Most_urgent_call4.Before tasks2 none u0 := by
    refine ⟨hload_u0, hpc_u0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hcode0_u0
    · first | rfl | assumption | omega | (exact rfl) | ((try simp only [hg_u0_2, hg_u0_22, hg_u0_26, hc0_11, hc0_12, hc0_14, hc0_16]); first | assumption | bv_omega | omega) | (unfold Steps; (try simp only [hg_u0_2, hg_u0_22, hg_u0_26, hc0_11, hc0_12, hc0_14, hc0_16]); bv_omega) | (simp; omega)
    · first | rfl | assumption | omega | (exact rfl) | ((try simp only [hg_u0_2, hg_u0_22, hg_u0_26, hc0_11, hc0_12, hc0_14, hc0_16]); first | assumption | bv_omega | omega) | (unfold Steps; (try simp only [hg_u0_2, hg_u0_22, hg_u0_26, hc0_11, hc0_12, hc0_14, hc0_16]); bv_omega) | (simp; omega)
    · first | rfl | assumption | omega | (exact rfl) | ((try simp only [hg_u0_2, hg_u0_22, hg_u0_26, hc0_11, hc0_12, hc0_14, hc0_16]); first | assumption | bv_omega | omega) | (unfold Steps; (try simp only [hg_u0_2, hg_u0_22, hg_u0_26, hc0_11, hc0_12, hc0_14, hc0_16]); bv_omega) | (simp; omega)
    · intro j hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl | rfl
      · refine (to_most_urgent_call4 he0_u0).of_word (fun _ => rfl) rfl ?_ rfl
        (first | (with_reducible rfl) | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_22, hg_u0_26, hc0_11, hc0_12, hc0_14, hc0_16]); first | done | bv_omega))
      · refine (to_most_urgent_call4 he1_u0).of_word (fun _ => rfl) rfl ?_ rfl
        (first | (with_reducible rfl) | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_22, hg_u0_26, hc0_11, hc0_12, hc0_14, hc0_16]); first | done | bv_omega))
      · refine (to_most_urgent_call4 he2_u0).of_word (fun _ => rfl) rfl ?_ rfl
        (first | (with_reducible rfl) | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_22, hg_u0_26, hc0_11, hc0_12, hc0_14, hc0_16]); first | done | bv_omega))
      · refine (to_most_urgent_call4 he3_u0).of_word (fun _ => rfl) rfl ?_ rfl
        (first | (with_reducible rfl) | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_22, hg_u0_26, hc0_11, hc0_12, hc0_14, hc0_16]); first | done | bv_omega))
      · refine (to_most_urgent_call4 he4_u0).of_word (fun _ => rfl) rfl ?_ rfl
        (first | (with_reducible rfl) | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_22, hg_u0_26, hc0_11, hc0_12, hc0_14, hc0_16]); first | done | bv_omega))
    · first | rfl | assumption | omega | (exact rfl) | ((try simp only [hg_u0_2, hg_u0_22, hg_u0_26, hc0_11, hc0_12, hc0_14, hc0_16]); first | assumption | bv_omega | omega) | (unfold Steps; (try simp only [hg_u0_2, hg_u0_22, hg_u0_26, hc0_11, hc0_12, hc0_14, hc0_16]); bv_omega) | (simp; omega)
    · intro _
      refine (to_most_urgent_call4_row he0_u0).of_word (fun _ => rfl) rfl ?_ rfl
      (first | (with_reducible rfl) | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_22, hg_u0_26, hc0_11, hc0_12, hc0_14, hc0_16]); first | done | bv_omega))
    · intro _
      refine (to_most_urgent_call4_row he1_u0).of_word (fun _ => rfl) rfl ?_ rfl
      (first | (with_reducible rfl) | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_22, hg_u0_26, hc0_11, hc0_12, hc0_14, hc0_16]); first | done | bv_omega))
    · intro _
      refine (to_most_urgent_call4_row he2_u0).of_word (fun _ => rfl) rfl ?_ rfl
      (first | (with_reducible rfl) | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_22, hg_u0_26, hc0_11, hc0_12, hc0_14, hc0_16]); first | done | bv_omega))
    · intro _
      refine (to_most_urgent_call4_row he3_u0).of_word (fun _ => rfl) rfl ?_ rfl
      (first | (with_reducible rfl) | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_22, hg_u0_26, hc0_11, hc0_12, hc0_14, hc0_16]); first | done | bv_omega))
    · intro _
      refine (to_most_urgent_call4_row he4_u0).of_word (fun _ => rfl) rfl ?_ rfl
      (first | (with_reducible rfl) | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_22, hg_u0_26, hc0_11, hc0_12, hc0_14, hc0_16]); first | done | bv_omega))
  unfold sched.pick_next
  refine returns_then (Most_urgent_call4.called tasks2 none u0 hb1) fun run u1 hq1 => ?_
  obtain ⟨hpc_u1, hw1, hk1_u1⟩ := hq1
  have hload_u1 : Loaded u1.mem entry code := hw1.1 ▸ hload_u0
  have hs_u1 : WroteAll [1#5, 5#5, 6#5, 7#5, 10#5, 11#5, 13#5, 14#5, 15#5, 16#5, 17#5, 28#5] [] u0 u1 :=
    WroteAll.then (zs := [1#5, 5#5, 6#5, 7#5, 10#5, 11#5, 13#5, 14#5, 15#5, 16#5, 17#5, 28#5]) hs_u0 (hw1.all _) (by decide) (by decide)
  have hg_u1_2 : u1.get 2#5 = s.get 2#5 := (hw1.get (by decide)).trans hg_u0_2
  have hg_u1_22 : u1.get 22#5 = s.get 22#5 := (hw1.get (by decide)).trans hg_u0_22
  have hg_u1_26 : u1.get 26#5 = s.get 26#5 := (hw1.get (by decide)).trans hg_u0_26
  have he0_u1 : Wake_expired.Entry u1 (u0.get 11#5 - BitVec.ofNat 32 (80 * (tasks2.val.length - 0))) (tasks2.val[0]'(by omega)) :=
    he0_u0.near fun d hd => hs_u1.word _ (fun _ hp => (List.not_mem_nil hp).elim)
  have he1_u1 : Wake_expired.Entry u1 (u0.get 11#5 - BitVec.ofNat 32 (80 * (tasks2.val.length - 1))) (tasks2.val[1]'(by omega)) :=
    he1_u0.near fun d hd => hs_u1.word _ (fun _ hp => (List.not_mem_nil hp).elim)
  have he2_u1 : Wake_expired.Entry u1 (u0.get 11#5 - BitVec.ofNat 32 (80 * (tasks2.val.length - 2))) (tasks2.val[2]'(by omega)) :=
    he2_u0.near fun d hd => hs_u1.word _ (fun _ hp => (List.not_mem_nil hp).elim)
  have he3_u1 : Wake_expired.Entry u1 (u0.get 11#5 - BitVec.ofNat 32 (80 * (tasks2.val.length - 3))) (tasks2.val[3]'(by omega)) :=
    he3_u0.near fun d hd => hs_u1.word _ (fun _ hp => (List.not_mem_nil hp).elim)
  have he4_u1 : Wake_expired.Entry u1 (u0.get 11#5 - BitVec.ofNat 32 (80 * (tasks2.val.length - 4))) (tasks2.val[4]'(by omega)) :=
    he4_u0.near fun d hd => hs_u1.word _ (fun _ hp => (List.not_mem_nil hp).elim)
  have hcode0_u1 : Loaded u1.mem MC.Image.IpcUrgent.entry MC.Image.IpcUrgent.code := hw1.1 ▸ hcode0_u0
  have hb2 : Next_deadline.Before tasks2 u1 := by
    refine ⟨hload_u1, hpc_u1, ?_, ?_, ?_⟩
    · first | rfl | assumption | omega | (exact rfl) | ((try simp only [hg_u0_2, hg_u0_22, hg_u0_26, hg_u1_2, hg_u1_22, hg_u1_26, hc0_11, hc0_12, hc0_14, hc0_16]); first | assumption | bv_omega | omega) | (unfold Steps; (try simp only [hg_u0_2, hg_u0_22, hg_u0_26, hg_u1_2, hg_u1_22, hg_u1_26, hc0_11, hc0_12, hc0_14, hc0_16]); bv_omega) | (simp; omega)
    · first | rfl | assumption | omega | (exact rfl) | ((try simp only [hg_u0_2, hg_u0_22, hg_u0_26, hg_u1_2, hg_u1_22, hg_u1_26, hc0_11, hc0_12, hc0_14, hc0_16]); first | assumption | bv_omega | omega) | (unfold Steps; (try simp only [hg_u0_2, hg_u0_22, hg_u0_26, hg_u1_2, hg_u1_22, hg_u1_26, hc0_11, hc0_12, hc0_14, hc0_16]); bv_omega) | (simp; omega)
    · intro j hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl | rfl
      · refine (to_next_deadline he0_u1).of_word (fun _ => rfl) rfl ?_ rfl
        (first | (with_reducible rfl) | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_22, hg_u0_26, hg_u1_2, hg_u1_22, hg_u1_26, hc0_11, hc0_12, hc0_14, hc0_16]); first | done | bv_omega))
      · refine (to_next_deadline he1_u1).of_word (fun _ => rfl) rfl ?_ rfl
        (first | (with_reducible rfl) | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_22, hg_u0_26, hg_u1_2, hg_u1_22, hg_u1_26, hc0_11, hc0_12, hc0_14, hc0_16]); first | done | bv_omega))
      · refine (to_next_deadline he2_u1).of_word (fun _ => rfl) rfl ?_ rfl
        (first | (with_reducible rfl) | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_22, hg_u0_26, hg_u1_2, hg_u1_22, hg_u1_26, hc0_11, hc0_12, hc0_14, hc0_16]); first | done | bv_omega))
      · refine (to_next_deadline he3_u1).of_word (fun _ => rfl) rfl ?_ rfl
        (first | (with_reducible rfl) | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_22, hg_u0_26, hg_u1_2, hg_u1_22, hg_u1_26, hc0_11, hc0_12, hc0_14, hc0_16]); first | done | bv_omega))
      · refine (to_next_deadline he4_u1).of_word (fun _ => rfl) rfl ?_ rfl
        (first | (with_reducible rfl) | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_22, hg_u0_26, hg_u1_2, hg_u1_22, hg_u1_26, hc0_11, hc0_12, hc0_14, hc0_16]); first | done | bv_omega))
  refine returns_then (Next_deadline.leaves tasks2 u1 hb2) fun due u2 hq2 => ?_
  obtain ⟨⟨hpc_u2, hw2, hk2_u2⟩, hleft2⟩ := hq2
  obtain ⟨hc2_5, hc2_12, hc2_13, hc2_16⟩ := hleft2
  have hload_u2 : Loaded u2.mem entry code := hw2.1 ▸ hload_u1
  have hs_u2 : WroteAll [1#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 21#5, 28#5] [] u0 u2 :=
    WroteAll.then (zs := [1#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 21#5, 28#5]) hs_u1 (hw2.all _) (by decide) (by decide)
  have hg_u2_2 : u2.get 2#5 = s.get 2#5 := (hw2.get (by decide)).trans hg_u1_2
  have hg_u2_22 : u2.get 22#5 = s.get 22#5 := (hw2.get (by decide)).trans hg_u1_22
  have hg_u2_26 : u2.get 26#5 = s.get 26#5 := (hw2.get (by decide)).trans hg_u1_26
  have he0_u2 : Wake_expired.Entry u2 (u0.get 11#5 - BitVec.ofNat 32 (80 * (tasks2.val.length - 0))) (tasks2.val[0]'(by omega)) :=
    he0_u0.near fun d hd => hs_u2.word _ (fun _ hp => (List.not_mem_nil hp).elim)
  have he1_u2 : Wake_expired.Entry u2 (u0.get 11#5 - BitVec.ofNat 32 (80 * (tasks2.val.length - 1))) (tasks2.val[1]'(by omega)) :=
    he1_u0.near fun d hd => hs_u2.word _ (fun _ hp => (List.not_mem_nil hp).elim)
  have he2_u2 : Wake_expired.Entry u2 (u0.get 11#5 - BitVec.ofNat 32 (80 * (tasks2.val.length - 2))) (tasks2.val[2]'(by omega)) :=
    he2_u0.near fun d hd => hs_u2.word _ (fun _ hp => (List.not_mem_nil hp).elim)
  have he3_u2 : Wake_expired.Entry u2 (u0.get 11#5 - BitVec.ofNat 32 (80 * (tasks2.val.length - 3))) (tasks2.val[3]'(by omega)) :=
    he3_u0.near fun d hd => hs_u2.word _ (fun _ hp => (List.not_mem_nil hp).elim)
  have he4_u2 : Wake_expired.Entry u2 (u0.get 11#5 - BitVec.ofNat 32 (80 * (tasks2.val.length - 4))) (tasks2.val[4]'(by omega)) :=
    he4_u0.near fun d hd => hs_u2.word _ (fun _ hp => (List.not_mem_nil hp).elim)
  have hcode0_u2 : Loaded u2.mem MC.Image.IpcUrgent.entry MC.Image.IpcUrgent.code := hw2.1 ▸ hcode0_u1
  have hk1_u2 : MC.Find.IpcUrgent.Most_urgent.Kept (u2.get 10#5) (u2.get 5#5) run := by
    rw [hc2_5, hw2.get (by decide)]
    exact hk1_u1
  refine Gen.Returns.ok_iff.mpr (Leads.here ⟨hpc_u2, ?_, fun k hk => ?_, hk1_u2, hk2_u2⟩)
  · exact WroteAll.then (zs := [1#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 21#5, 28#5]) (hw0.all (by simp)) (hs_u2.more (by simp)) (by decide) (by decide)
  · (try dsimp only at hk ⊢)
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · refine he0_u2.at ?_ rfl
      (first | (with_reducible rfl) | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_22, hg_u0_26, hg_u1_2, hg_u1_22, hg_u1_26, hg_u2_2, hg_u2_22, hg_u2_26, hc0_11, hc0_12, hc0_14, hc0_16]); first | done | bv_omega))
    · refine he1_u2.at ?_ rfl
      (first | (with_reducible rfl) | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_22, hg_u0_26, hg_u1_2, hg_u1_22, hg_u1_26, hg_u2_2, hg_u2_22, hg_u2_26, hc0_11, hc0_12, hc0_14, hc0_16]); first | done | bv_omega))
    · refine he2_u2.at ?_ rfl
      (first | (with_reducible rfl) | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_22, hg_u0_26, hg_u1_2, hg_u1_22, hg_u1_26, hg_u2_2, hg_u2_22, hg_u2_26, hc0_11, hc0_12, hc0_14, hc0_16]); first | done | bv_omega))
    · refine he3_u2.at ?_ rfl
      (first | (with_reducible rfl) | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_22, hg_u0_26, hg_u1_2, hg_u1_22, hg_u1_26, hg_u2_2, hg_u2_22, hg_u2_26, hc0_11, hc0_12, hc0_14, hc0_16]); first | done | bv_omega))
    · refine he4_u2.at ?_ rfl
      (first | (with_reducible rfl) | ((try simp only [↓reduceIte, Nat.succ_ne_zero, hg_u0_2, hg_u0_22, hg_u0_26, hg_u1_2, hg_u1_22, hg_u1_26, hg_u2_2, hg_u2_22, hg_u2_26, hc0_11, hc0_12, hc0_14, hc0_16]); first | done | bv_omega))

#print axioms chain
#print axioms decide_eq

end MC.Find.IpcTrap.ChainDecide
