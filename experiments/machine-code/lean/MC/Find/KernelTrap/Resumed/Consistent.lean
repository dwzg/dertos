import MC.Find.KernelTrap.Inline.Consistent
import MC.Find.KernelTrap.Inline.ConsistentSomeTid
import MC.Find.KernelTrap.Resumed.Read

/-!
# `kernel.consistent` in its caller, from the reads of its arguments to where the caller goes on

Written by `tools/reads.py`. Before the copy of the function, the caller
reads `current`, `last` from where it keeps each twice: the value, and
its mirror with every bit inverted (`Twice`, in the layout of the debug
information). From the first read on (at 0x80004df2), the caller goes on
at 0x80004f86 exactly where every value is intact and the model's function
answers true; otherwise it enters the board's halt (at 0x80006488) with
the reason 4 (`Halt::StateCorrupt`) in register 12.
-/

open MC MC.Image.KernelTrap
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.KernelTrap.ReadConsistent

open DeRTOS.Spec DeRTOS.Proofs

/-- At the first read: the two copies of each value where the kernel
keeps them, and what the copy of the function asks of the rest. -/
structure Before (tasks : Slice task.Task) (channels : Slice config.Channel) (current : Option Std.Usize) (last : Std.U64) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  read : Loaded s.mem MC.Image.KernelRead.entry MC.Image.KernelRead.code
  pc : s.pc = 0x80004df2#32
  current : OrNone 4294967295#32 (s.word (s.get 24#5 + 824#32)) current
  given_1 : tasks.val.length = 2
  settled_r0 : wide (s.word (s.get 24#5 + 832#32)) (s.word (s.get 24#5 + 836#32)) = last.val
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

/-- Every word of the second copy of each value is the first's, inverted. -/
def Intact (s : State) : Prop :=
  s.word (s.get 24#5 + 828#32) = ~~~ s.word (s.get 24#5 + 824#32) ∧
  s.word (s.get 24#5 + 840#32) = ~~~ s.word (s.get 24#5 + 832#32) ∧
  s.word (s.get 24#5 + 844#32) = ~~~ s.word (s.get 24#5 + 836#32)

/-- The board's halt, entered with `Halt::StateCorrupt`. -/
def Halted (s : State) : Prop := s.pc = 0x80006488#32 ∧ s.get 12#5 = 4#32

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6400000 in
/-- From the first read, the caller goes on where the values are intact and
the model's function answers true, and halts otherwise. -/
theorem resumes (tasks : Slice task.Task) (channels : Slice config.Channel) (current : Option Std.Usize) (last : Std.U64) (s : State) (h : Before tasks channels current last s) :
    Leads s fun u =>
      (Intact s ∧ Consistent tasks.val channels.val (answer current) last.val →
        u.pc = 0x80004f86#32 ∧ WroteAll [1#5, 5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 19#5, 22#5, 23#5, 27#5] [(s.get 2#5 + 12#32, 4), (s.get 2#5 + 60#32, 4)] s u ∧ u.get 19#5 = s.word (s.get 24#5 + 824#32) ∧ u.get 22#5 = s.word (s.get 2#5 + 80#32) ∧ u.get 23#5 = s.word (s.get 24#5 + 832#32) ∧ u.get 27#5 = s.word (s.get 24#5 + 836#32)) ∧
      (¬ (Intact s ∧ Consistent tasks.val channels.val (answer current) last.val) → Halted u) := by
  have link : Leads s fun w =>
      (¬ s.word (s.get 24#5 + 828#32) = ~~~ s.word (s.get 24#5 + 824#32) ∧ Halted w) ∨
      (s.word (s.get 24#5 + 828#32) = ~~~ s.word (s.get 24#5 + 824#32) ∧ w.pc = 0x80004310#32 ∧
        Wrote [1#5, 10#5, 11#5, 12#5, 13#5, 19#5, 22#5, 23#5, 27#5] s w ∧
        w.get 1#5 = 0x80004e26#32 ∧
        w.get 10#5 = s.word (s.get 24#5 + 832#32) ∧
        w.get 11#5 = s.word (s.get 24#5 + 836#32) ∧
        w.get 12#5 = s.word (s.get 24#5 + 840#32) ∧
        w.get 13#5 = s.word (s.get 24#5 + 844#32) ∧
        w.get 19#5 = s.word (s.get 24#5 + 824#32) ∧
        w.get 22#5 = s.word (s.get 2#5 + 80#32) ∧
        w.get 23#5 = s.word (s.get 24#5 + 832#32) ∧
        w.get 27#5 = s.word (s.get 24#5 + 836#32)) := by
    have hl := h.loaded
    have hp := h.pc
    walk_all 0x80004310#32, 0x80006488#32
    all_goals (arrive; subst_vars)
    all_goals first
      | (rename_i hf; refine Or.inr ⟨mirror_iff.mp hf, ?_⟩
         repeat (with_reducible refine And.intro ?_ ?_)
         all_goals first
           | (tidy; done)
           | ((repeat (with_reducible first | refine Wrote.jump ?_ _ | refine Wrote.set ?_ (by decide) _)); exact Wrote.none _ _))
      | (rename_i hf; exact Or.inl ⟨fun he => hf (mirror_iff.mpr he), by tidy, by tidy⟩)
  refine Leads.then link fun w hw => ?_
  rcases hw with ⟨hn, hpw, h4⟩ | ⟨hc, hpw, hww, h1, h10, h11, h12, h13, h19, h22, h23, h27⟩
  · exact Leads.here ⟨fun hi => absurd hi.1.1 hn, fun _ => ⟨hpw, h4⟩⟩
  refine Leads.then (MC.Find.KernelTrap.Read.read w (by rw [hww.1]; exact h.read) hpw) fun u hu => ?_
  by_cases hf : w.get 12#5 = ~~~ w.get 10#5 ∧ w.get 13#5 = ~~~ w.get 11#5
  swap
  · obtain ⟨hp, h4⟩ := hu.2 hf
    refine Leads.here ⟨fun hi => (hf ?_).elim, fun _ => ⟨hp, h4⟩⟩
    rw [h10, h11, h12, h13]; exact hi.1.2
  obtain ⟨j12, j13, rfl⟩ := hu.1 hf
  rw [h10, h11, h12, h13] at hf
  have hi : Intact s := ⟨hc, hf⟩
  have hwu : Wrote [1#5, 10#5, 11#5, 12#5, 13#5, 19#5, 22#5, 23#5, 27#5] s (((w.set 12#5 j12).set 13#5 j13).jump (w.get 1#5 &&& ~~~1#32)) :=
    Wrote.then (ys := [12#5, 13#5]) hww (by (repeat (with_reducible first | refine Wrote.jump ?_ _ | refine Wrote.set ?_ (by decide) _)); exact Wrote.none _ _) (by decide) (by decide)
  generalize hu0 : ((w.set 12#5 j12).set 13#5 j13).jump (w.get 1#5 &&& ~~~1#32) = u0 at hwu
  have hpu : u0.pc = 0x80004e26#32 := by rw [← hu0, h1]; rfl
  have hk2 : u0.get 2#5 = s.get 2#5 := hwu.get (by decide)
  have hk18 : u0.get 18#5 = s.get 18#5 := hwu.get (by decide)
  have hk20 : u0.get 20#5 = s.get 20#5 := hwu.get (by decide)
  replace h19 : u0.get 19#5 = s.word (s.get 24#5 + 824#32) := by rw [← hu0]; tidy; first | done | exact h19
  replace h22 : u0.get 22#5 = s.word (s.get 2#5 + 80#32) := by rw [← hu0]; tidy; first | done | exact h22
  replace h23 : u0.get 23#5 = s.word (s.get 24#5 + 832#32) := by rw [← hu0]; tidy; first | done | exact h23
  replace h27 : u0.get 27#5 = s.word (s.get 24#5 + 836#32) := by rw [← hu0]; tidy; first | done | exact h27
  have hloaded : Loaded u0.mem entry code := by rw [hwu.1]; exact h.loaded
  have hcur := h.current
  cases current with
  | none =>
    have hb : MC.Find.KernelTrap.InlineConsistent.Before tasks channels last u0 :=
      ⟨(by rw [hwu.1]; exact h.loaded),
        (hpu),
        (by rw [h19]; exact hcur),
        (by first | (with_reducible exact h.given_1) | (rw [hwu.1]; with_reducible exact h.given_1) | (simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]; with_reducible exact h.given_1)),
        (by first | (with_reducible exact h.settled_r0) | (rw [hwu.1]; with_reducible exact h.settled_r0) | (simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]; with_reducible exact h.settled_r0)),
        (by intro j hj; refine (h.settled_table j hj).of_word (fun a => hwu.word a) hwu.1 ?_ rfl; simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]),
        (by intro j hj; refine (h.waits_permitted_table j hj).of_word (fun a => hwu.word a) hwu.1 ?_ rfl; simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]),
        (by first | (with_reducible exact h.waits_permitted_inner_more) | (rw [hwu.1]; with_reducible exact h.waits_permitted_inner_more) | (simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]; with_reducible exact h.waits_permitted_inner_more)),
        (by first | (with_reducible exact h.waits_permitted_inner_rest) | (rw [hwu.1]; with_reducible exact h.waits_permitted_inner_rest) | (simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]; with_reducible exact h.waits_permitted_inner_rest)),
        (by intro j hj; refine (h.waits_permitted_inner_table j hj).of_word (fun a => hwu.word a) hwu.1 ?_ rfl; simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]),
        (by first | (with_reducible exact h.waits_permitted_guard0) | (rw [hwu.1]; with_reducible exact h.waits_permitted_guard0) | (simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]; with_reducible exact h.waits_permitted_guard0)),
        (by first | (with_reducible exact h.attentive_rest) | (rw [hwu.1]; with_reducible exact h.attentive_rest) | (simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]; with_reducible exact h.attentive_rest)),
        (by intro j hj; refine (h.attentive_table j hj).of_word (fun a => hwu.word a) hwu.1 ?_ rfl; simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]),
        (by intro j hj; refine (h.most_urgent_table j hj).of_word (fun a => hwu.word a) hwu.1 ?_ rfl; simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]),
        (by intro hh; refine (h.most_urgent_all0 hh).of_word (fun a => hwu.word a) hwu.1 ?_ rfl; simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]),
        (by intro hh; refine (h.most_urgent_all1 hh).of_word (fun a => hwu.word a) hwu.1 ?_ rfl; simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]),
        (by first | (with_reducible exact h.apart_settled_table0) | (rw [hwu.1]; with_reducible exact h.apart_settled_table0) | (simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]; with_reducible exact h.apart_settled_table0)),
        (by first | (with_reducible exact h.apart_settled_table1) | (rw [hwu.1]; with_reducible exact h.apart_settled_table1) | (simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]; with_reducible exact h.apart_settled_table1)),
        (by first | (with_reducible exact h.apart_waits_permitted_inner_table) | (rw [hwu.1]; with_reducible exact h.apart_waits_permitted_inner_table) | (simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]; with_reducible exact h.apart_waits_permitted_inner_table)),
        (by first | (with_reducible exact h.apart_attentive_table) | (rw [hwu.1]; with_reducible exact h.apart_attentive_table) | (simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]; with_reducible exact h.apart_attentive_table)),
        (by first | (with_reducible exact h.apart_most_urgent_all1) | (rw [hwu.1]; with_reducible exact h.apart_most_urgent_all1) | (simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]; with_reducible exact h.apart_most_urgent_all1)),
        (by first | (with_reducible exact h.code_frame) | (rw [hwu.1]; with_reducible exact h.code_frame) | (simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]; with_reducible exact h.code_frame))⟩
    obtain ⟨r, _, hr1, hr2⟩ := returned (MC.Find.KernelTrap.InlineConsistent.computes tasks channels last u0 hb)
    refine Leads.then hr2 fun v hv => ?_
    obtain ⟨hpv, hwv⟩ := hv
    simp only [hk2, hk18, hk20] at hwv
    cases r
    · simp only [Bool.false_eq_true, ↓reduceIte] at hpv
      have hcf := hb.code_frame
      simp only [hk2, hk18, hk20] at hcf
      have hl := hloaded.wrote_in (hwv.within (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        repeat' apply And.intro
        all_goals bv_omega)) hcf
      walk_all 0x80006488#32
      all_goals (arrive; first
        | exact ⟨fun hh => absurd (hr1.mpr hh.2) (by decide), fun _ => ⟨by tidy, by tidy⟩⟩
        | exact ⟨fun hh => absurd (hr1.mpr hh.2) (by decide), fun _ => trivial⟩)
    · refine Leads.here ⟨fun _ => ⟨by simpa using hpv, WroteAll.then (hwu.all _) hwv (by decide) (by decide), (hwv.get (by decide)).trans h19, (hwv.get (by decide)).trans h22, (hwv.get (by decide)).trans h23, (hwv.get (by decide)).trans h27⟩, fun hn => (hn ⟨hi, hr1.mp rfl⟩).elim⟩
  | some tid =>
    have hb : MC.Find.KernelTrap.InlineConsistentSomeTid.Before tasks channels tid last u0 :=
      ⟨(by rw [hwu.1]; exact h.loaded),
        (hpu),
        (by rw [h19]; exact hcur.1),
        (by rw [h19]; exact hcur.2),
        (by first | (with_reducible exact h.given_1) | (rw [hwu.1]; with_reducible exact h.given_1) | (simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]; with_reducible exact h.given_1)),
        (by first | (with_reducible exact h.settled_r0) | (rw [hwu.1]; with_reducible exact h.settled_r0) | (simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]; with_reducible exact h.settled_r0)),
        (by intro j hj; refine (h.settled_table j hj).of_word (fun a => hwu.word a) hwu.1 ?_ rfl; simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]),
        (by intro j hj; refine (h.waits_permitted_table j hj).of_word (fun a => hwu.word a) hwu.1 ?_ rfl; simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]),
        (by first | (with_reducible exact h.waits_permitted_inner_more) | (rw [hwu.1]; with_reducible exact h.waits_permitted_inner_more) | (simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]; with_reducible exact h.waits_permitted_inner_more)),
        (by first | (with_reducible exact h.waits_permitted_inner_rest) | (rw [hwu.1]; with_reducible exact h.waits_permitted_inner_rest) | (simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]; with_reducible exact h.waits_permitted_inner_rest)),
        (by intro j hj; refine (h.waits_permitted_inner_table j hj).of_word (fun a => hwu.word a) hwu.1 ?_ rfl; simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]),
        (by first | (with_reducible exact h.waits_permitted_guard0) | (rw [hwu.1]; with_reducible exact h.waits_permitted_guard0) | (simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]; with_reducible exact h.waits_permitted_guard0)),
        (by first | (with_reducible exact h.attentive_rest) | (rw [hwu.1]; with_reducible exact h.attentive_rest) | (simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]; with_reducible exact h.attentive_rest)),
        (by intro j hj; refine (h.attentive_table j hj).of_word (fun a => hwu.word a) hwu.1 ?_ rfl; simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]),
        (by intro j hj; refine (h.most_urgent_table j hj).of_word (fun a => hwu.word a) hwu.1 ?_ rfl; simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]),
        (by intro hh; refine (h.most_urgent_all0 hh).of_word (fun a => hwu.word a) hwu.1 ?_ rfl; simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]),
        (by intro hh; refine (h.most_urgent_all1 hh).of_word (fun a => hwu.word a) hwu.1 ?_ rfl; simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]),
        (by first | (with_reducible exact h.apart_settled_table0) | (rw [hwu.1]; with_reducible exact h.apart_settled_table0) | (simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]; with_reducible exact h.apart_settled_table0)),
        (by first | (with_reducible exact h.apart_settled_table1) | (rw [hwu.1]; with_reducible exact h.apart_settled_table1) | (simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]; with_reducible exact h.apart_settled_table1)),
        (by first | (with_reducible exact h.apart_waits_permitted_inner_table) | (rw [hwu.1]; with_reducible exact h.apart_waits_permitted_inner_table) | (simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]; with_reducible exact h.apart_waits_permitted_inner_table)),
        (by first | (with_reducible exact h.apart_attentive_table) | (rw [hwu.1]; with_reducible exact h.apart_attentive_table) | (simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]; with_reducible exact h.apart_attentive_table)),
        (by first | (with_reducible exact h.apart_most_urgent_all1) | (rw [hwu.1]; with_reducible exact h.apart_most_urgent_all1) | (simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]; with_reducible exact h.apart_most_urgent_all1)),
        (by first | (with_reducible exact h.code_frame) | (rw [hwu.1]; with_reducible exact h.code_frame) | (simp only [hk2, hk18, hk20, h19, h22, h23, h27, hwu.word]; with_reducible exact h.code_frame))⟩
    obtain ⟨r, _, hr1, hr2⟩ := returned (MC.Find.KernelTrap.InlineConsistentSomeTid.computes tasks channels tid last u0 hb)
    refine Leads.then hr2 fun v hv => ?_
    obtain ⟨hpv, hwv⟩ := hv
    simp only [hk2, hk18, hk20] at hwv
    cases r
    · simp only [Bool.false_eq_true, ↓reduceIte] at hpv
      have hcf := hb.code_frame
      simp only [hk2, hk18, hk20] at hcf
      have hl := hloaded.wrote_in (hwv.within (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        repeat' apply And.intro
        all_goals bv_omega)) hcf
      walk_all 0x80006488#32
      all_goals (arrive; first
        | exact ⟨fun hh => absurd (hr1.mpr hh.2) (by decide), fun _ => ⟨by tidy, by tidy⟩⟩
        | exact ⟨fun hh => absurd (hr1.mpr hh.2) (by decide), fun _ => trivial⟩)
    · refine Leads.here ⟨fun _ => ⟨by simpa using hpv, WroteAll.then (hwu.all _) hwv (by decide) (by decide), (hwv.get (by decide)).trans h19, (hwv.get (by decide)).trans h22, (hwv.get (by decide)).trans h23, (hwv.get (by decide)).trans h27⟩, fun hn => (hn ⟨hi, hr1.mp rfl⟩).elim⟩

#print axioms resumes

end MC.Find.KernelTrap.ReadConsistent
