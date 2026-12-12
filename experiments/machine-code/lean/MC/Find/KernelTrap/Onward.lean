import MC.Proof.KernelTrapLoops
import MC.Find.KernelTrap.Resumed.Consistent
import MC.Find.Onward

/-!
# From where the entry goes on after `kernel.consistent` to the end of `check`

Written by `tools/onward.py`. From 0x80004f86, where the theorem of
`tools/reads.py` leaves the entry, the machine comes to 0x8000509e, where
the copy of `check` in the entry ends, with the 160 bytes that `memcpy`
copied there equal to those it copied from; or it enters the board's halt
(at 0x80006488) with one of the reasons 3, 4 in register 12.
What follows a loop after which every way ends is a theorem of its own.
`continues` joins `onward` with the reads' theorem `resumes`.
-/

set_option linter.unusedVariables false
set_option maxRecDepth 4000
set_option maxHeartbeats 32000000

open MC MC.Image.KernelTrap MC.Proof

namespace MC.Find.KernelTrap.Onward

set_option hygiene false in
/-- A side condition of a call or a loop, from the windows. -/
local macro "beside" : tactic =>
  `(tactic| first
      | (tidy; done)
      | (tidy; first
        | with_reducible assumption
        | (refine Apart.of_part (Apart.part apart2_24 ?_ ?_) ?_ <;> (clear * -; first | decide | bv_omega))
        | (refine Apart.symm (Apart.of_part (Apart.part apart2_24 ?_ ?_) ?_) ?_ <;> (clear * -; first | decide | bv_omega))
        | (clear * - fit2 room2 fit24; bv_omega)
        | apart_base))

theorem rest_80004ff4 (s : State)
    (hload : Loaded s.mem entry code)
    (hl0 : Loaded s.mem Image.KernelGet.entry Image.KernelGet.code)
    (hl1 : Loaded s.mem Image.KernelMemcmp.entry Image.KernelMemcmp.code)
    (hl2 : Loaded s.mem Image.KernelMemcpy.entry Image.KernelMemcpy.code)
    (hpc : s.pc = 0x80004ff4#32)
    (fit2 : (s.get 2#5).toNat + 348 < 2 ^ 32)
    (room2 : 272 ≤ (s.get 2#5).toNat)
    (fit24 : (s.get 24#5).toNat + 864 < 2 ^ 32)
    (code2 : Apart entry code.size (s.get 2#5 + 4294967024#32) 620)
    (code2_0 : Apart Image.KernelGet.entry Image.KernelGet.code.size (s.get 2#5 + 4294967024#32) 620)
    (code2_1 : Apart Image.KernelMemcmp.entry Image.KernelMemcmp.code.size (s.get 2#5 + 4294967024#32) 620)
    (code2_2 : Apart Image.KernelMemcpy.entry Image.KernelMemcpy.code.size (s.get 2#5 + 4294967024#32) 620)
    (code24 : Apart entry code.size (s.get 24#5 + 312#32) 552)
    (code24_0 : Apart Image.KernelGet.entry Image.KernelGet.code.size (s.get 24#5 + 312#32) 552)
    (code24_1 : Apart Image.KernelMemcmp.entry Image.KernelMemcmp.code.size (s.get 24#5 + 312#32) 552)
    (code24_2 : Apart Image.KernelMemcpy.entry Image.KernelMemcpy.code.size (s.get 24#5 + 312#32) 552)
    (apart2_24 : Apart (s.get 2#5 + 4294967024#32) 620 (s.get 24#5 + 312#32) 552)
    (also0 : (s.get 2#5 + 216#32).toNat % 4 = (s.get 24#5 + 312#32).toNat % 4)
    (also1 : (s.get 2#5 + 216#32).toNat % 4 = (s.get 24#5 + 568#32).toNat % 4) :
    Leads s fun u =>
      (∃ f0 f1 f2 j1 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j20 j22 j28 j29 j30 j31, u = (((((((((((((((((((((((s.patch (s.get 2#5 + 4294967024#32) 272 f0).patch (s.get 2#5 + 216#32) 132 f1).patch (s.get 24#5 + 848#32) 16 f2).set 1#5 j1).set 5#5 j5).set 6#5 j6).set 7#5 j7).set 8#5 j8).set 9#5 j9).set 10#5 j10).set 11#5 j11).set 12#5 j12).set 13#5 j13).set 14#5 j14).set 15#5 j15).set 16#5 j16).set 17#5 j17).set 20#5 j20).set 22#5 j22).set 28#5 j28).set 29#5 j29).set 30#5 j30).set 31#5 j31).jump 0x8000509e#32) ∨
      (u.pc = 0x80006488#32 ∧ (u.get 12#5 = 4#32)) := by
  walk_forgetting 0x80004ff4#32, 0x8000509e#32, 0x80006488#32
  iterate 8 (
    ways_at 0x80004ff4#32 => (
      refine Leads.then (KernelTrapLoops.loop_80004ffc _ (by is_loaded) (by tidy) (by is_loaded) (by is_loaded) (by is_loaded) (by beside) (by beside) (by beside) (by beside) (by beside) (by beside) (by beside) (by beside) (by beside) (by beside) (by beside) (by beside) (by beside) (by beside) (by beside) (by beside)) ?_
      rintro u ⟨k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, p, rfl, (rfl | rfl)⟩ <;> settle
      all_goals walk_forgetting 0x80004ff4#32, 0x8000509e#32, 0x80006488#32))
  all_goals (arrive; first
    | (refine Or.inr ?_; first | decide | exact ⟨rfl, rfl⟩)
    | exact Or.inl ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, by
        only_wrote ([1#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 20#5, 22#5, 28#5, 29#5, 30#5, 31#5] : List Reg) in [(s.get 2#5 + 4294967024#32, 272), (s.get 2#5 + 216#32, 132), (s.get 24#5 + 848#32, 16)]⟩)

#print axioms rest_80004ff4

theorem onward (s : State)
    (hload : Loaded s.mem entry code)
    (hl0 : Loaded s.mem Image.Kernel.entry Image.Kernel.code)
    (hl1 : Loaded s.mem Image.KernelGet.entry Image.KernelGet.code)
    (hl2 : Loaded s.mem Image.KernelMemcmp.entry Image.KernelMemcmp.code)
    (hl3 : Loaded s.mem Image.KernelMemcpy.entry Image.KernelMemcpy.code)
    (hl4 : Loaded s.mem Image.KernelRead.entry Image.KernelRead.code)
    (hpc : s.pc = 0x80004f86#32)
    (fit2 : (s.get 2#5).toNat + 536 < 2 ^ 32)
    (room2 : 272 ≤ (s.get 2#5).toNat)
    (fit24 : (s.get 24#5).toNat + 864 < 2 ^ 32)
    (code2 : Apart entry code.size (s.get 2#5 + 4294967024#32) 808)
    (code2_0 : Apart Image.Kernel.entry Image.Kernel.code.size (s.get 2#5 + 4294967024#32) 808)
    (code2_1 : Apart Image.KernelGet.entry Image.KernelGet.code.size (s.get 2#5 + 4294967024#32) 808)
    (code2_2 : Apart Image.KernelMemcmp.entry Image.KernelMemcmp.code.size (s.get 2#5 + 4294967024#32) 808)
    (code2_3 : Apart Image.KernelMemcpy.entry Image.KernelMemcpy.code.size (s.get 2#5 + 4294967024#32) 808)
    (code2_4 : Apart Image.KernelRead.entry Image.KernelRead.code.size (s.get 2#5 + 4294967024#32) 808)
    (code24 : Apart entry code.size (s.get 24#5 + 312#32) 552)
    (code24_0 : Apart Image.Kernel.entry Image.Kernel.code.size (s.get 24#5 + 312#32) 552)
    (code24_1 : Apart Image.KernelGet.entry Image.KernelGet.code.size (s.get 24#5 + 312#32) 552)
    (code24_2 : Apart Image.KernelMemcmp.entry Image.KernelMemcmp.code.size (s.get 24#5 + 312#32) 552)
    (code24_3 : Apart Image.KernelMemcpy.entry Image.KernelMemcpy.code.size (s.get 24#5 + 312#32) 552)
    (code24_4 : Apart Image.KernelRead.entry Image.KernelRead.code.size (s.get 24#5 + 312#32) 552)
    (apart2_24 : Apart (s.get 2#5 + 4294967024#32) 808 (s.get 24#5 + 312#32) 552)
    (also0 : (s.get 2#5 + 216#32).toNat % 4 = (s.get 24#5 + 312#32).toNat % 4)
    (also1 : (s.get 2#5 + 216#32).toNat % 4 = (s.get 24#5 + 568#32).toNat % 4)
    (hregions : KernelCalls.Regions s (s.get 2#5 - 32#32) (s.word (s.get 2#5 + 40#32)) (s.word (s.get 2#5 + 76#32)).toNat)
    (table2 : Apart (s.word (s.get 2#5 + 40#32)) (20 * (s.word (s.get 2#5 + 76#32)).toNat) (s.get 2#5 + 4294967024#32) 808) :
    Leads s fun u =>
      (∃ f0 f1 f2 f3 f4 j1 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j20 j22 j28 j29 j30 j31, u = (((((((((((((((((((((((((s.patch (s.get 2#5 + 376#32) 160 f0).patch (s.get 2#5 + 4294967264#32) 32 f1).patch (s.get 2#5 + 4294967024#32) 272 f2).patch (s.get 2#5 + 216#32) 132 f3).patch (s.get 24#5 + 848#32) 16 f4).set 1#5 j1).set 5#5 j5).set 6#5 j6).set 7#5 j7).set 8#5 j8).set 9#5 j9).set 10#5 j10).set 11#5 j11).set 12#5 j12).set 13#5 j13).set 14#5 j14).set 15#5 j15).set 16#5 j16).set 17#5 j17).set 20#5 j20).set 22#5 j22).set 28#5 j28).set 29#5 j29).set 30#5 j30).set 31#5 j31).jump 0x8000509e#32 ∧
        ∀ i, i < 160 → u.mem (s.get 2#5 + 376#32 + BitVec.ofNat 32 i) = s.mem (s.get 2#5 + 216#32 + BitVec.ofNat 32 i)) ∨
      (u.pc = 0x80006488#32 ∧ (u.get 12#5 = 3#32 ∨ u.get 12#5 = 4#32)) := by
  walk_all 0x80004172#32, 0x80004310#32, 0x80004ff4#32, 0x8000509e#32, 0x80006488#32, 0x800066f2#32
  iterate 8 (
    ways_at 0x800066f2#32 => (
      refine Leads.then (KernelMemcpy.memcpy_bytes _ 160 (by is_loaded)
        (by simp only [State.jump_pc]; rfl) (by tidy) (by first | (tidy; done) | (tidy; bv_omega)) (by beside)
        (by tidy; constructor <;> bv_omega) (by tidy; right; bv_omega)) ?_
      rintro u ⟨m5, m6, m11, m12, m13, m14, m15, m16, m17, rfl⟩
      settle
      all_goals walk_all 0x80004172#32, 0x80004310#32, 0x80004ff4#32, 0x8000509e#32, 0x80006488#32, 0x800066f2#32)
    ways_at 0x80004310#32 => (
      refine Leads.then (MC.Find.KernelTrap.Read.read _ (by is_loaded) (by side)) ?_
      rintro u ⟨hyes, hno⟩
      rcases either hyes hno with ⟨n12, n13, rfl⟩ | ⟨hpc', hwhy⟩
      rotate_left
      · unname
        exact Leads.here (Or.inr ⟨hpc', by simp only [hwhy]; decide⟩)
      clear hyes hno
      settle
      all_goals walk_all 0x80004172#32, 0x80004310#32, 0x80004ff4#32, 0x8000509e#32, 0x80006488#32, 0x800066f2#32)
    ways_at 0x80004172#32 => (
      refine Leads.then (KernelCalls.images_passed _ (by is_loaded) (by simp only [State.jump_pc]; rfl) ?_) ?_
      · unname
        simp (disch := first | (constructor <;> bv_omega) | fail) only [State.copy_word_ne, State.put_word_ne]
        tidy
        exact KernelCalls.Regions.kept (by have := table2.after; have := table2.before; unmoved) hregions
      rintro u ⟨g0, g1, g5, g6, g7, g10, g11, g12, g13, g14, g15, g16, g17, g28, g29, g30, g31, rfl⟩
      settle
      all_goals walk_all 0x80004172#32, 0x80004310#32, 0x80004ff4#32, 0x8000509e#32, 0x80006488#32, 0x800066f2#32)
    ways_at 0x80004ff4#32 => (
      refine Leads.then (rest_80004ff4 _ (by is_loaded) (by is_loaded) (by is_loaded) (by is_loaded) (by tidy) (by beside) (by beside) (by beside) (by beside) (by beside) (by beside) (by beside) (by beside) (by beside) (by beside) (by beside) (by beside) (by beside) (by beside)) ?_
      rintro u (⟨k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22, rfl⟩ | ⟨hpc', hwhy⟩)
      rotate_left
      · unname
        exact Leads.here (Or.inr ⟨hpc', by simp only [hwhy]; decide⟩)
      settle
      all_goals walk_forgetting 0x80004172#32, 0x80004310#32, 0x80004ff4#32, 0x8000509e#32, 0x80006488#32, 0x800066f2#32))
  all_goals (arrive; first
    | (refine Or.inr ?_; first | decide | exact ⟨rfl, Or.inl rfl⟩ | exact ⟨rfl, Or.inr rfl⟩)
    | exact Or.inl ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, by
        only_wrote ([1#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 20#5, 22#5, 28#5, 29#5, 30#5, 31#5] : List Reg) in [(s.get 2#5 + 376#32, 160), (s.get 2#5 + 4294967264#32, 32), (s.get 2#5 + 4294967024#32, 272), (s.get 2#5 + 216#32, 132), (s.get 24#5 + 848#32, 16)], by
        intro i hi
        have : (BitVec.ofNat 32 i).toNat = i := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have := apart2_24.after
        have := apart2_24.before
        try simp only [State.jump_mem, State.set_mem]
        repeat (first
          | rw [State.patch_mem, passed _ _ (by bv_omega)]
          | rw [State.put_mem_ne _ _ (by bv_omega)]
          | rw [State.copy_mem, if_pos (by bv_omega)])
        congr 1
        bv_omega⟩)

#print axioms onward

section
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config DeRTOS.Spec DeRTOS.Proofs MC.Find.KernelTrap.ReadConsistent

/-- From where the entry reads the check's arguments: where they are intact
and the check answers yes, the machine comes to the end of `check`, with
the bytes that `memcpy` copied equal to those it copied from, or enters
the halt; where not, it halts. -/
theorem continues (tasks : Slice task.Task) (channels : Slice config.Channel) (current : Option Std.Usize) (last : Std.U64) (s : State) (h : Before tasks channels current last s)
    (hl0 : Loaded s.mem Image.Kernel.entry Image.Kernel.code)
    (hl1 : Loaded s.mem Image.KernelGet.entry Image.KernelGet.code)
    (hl2 : Loaded s.mem Image.KernelMemcmp.entry Image.KernelMemcmp.code)
    (hl3 : Loaded s.mem Image.KernelMemcpy.entry Image.KernelMemcpy.code)
    (fit2 : (s.get 2#5).toNat + 536 < 2 ^ 32)
    (room2 : 272 ≤ (s.get 2#5).toNat)
    (fit24 : (s.get 24#5).toNat + 864 < 2 ^ 32)
    (code2 : Apart entry code.size (s.get 2#5 + 4294967024#32) 808)
    (code2_0 : Apart Image.Kernel.entry Image.Kernel.code.size (s.get 2#5 + 4294967024#32) 808)
    (code2_1 : Apart Image.KernelGet.entry Image.KernelGet.code.size (s.get 2#5 + 4294967024#32) 808)
    (code2_2 : Apart Image.KernelMemcmp.entry Image.KernelMemcmp.code.size (s.get 2#5 + 4294967024#32) 808)
    (code2_3 : Apart Image.KernelMemcpy.entry Image.KernelMemcpy.code.size (s.get 2#5 + 4294967024#32) 808)
    (code2_4 : Apart Image.KernelRead.entry Image.KernelRead.code.size (s.get 2#5 + 4294967024#32) 808)
    (code24 : Apart entry code.size (s.get 24#5 + 312#32) 552)
    (code24_0 : Apart Image.Kernel.entry Image.Kernel.code.size (s.get 24#5 + 312#32) 552)
    (code24_1 : Apart Image.KernelGet.entry Image.KernelGet.code.size (s.get 24#5 + 312#32) 552)
    (code24_2 : Apart Image.KernelMemcmp.entry Image.KernelMemcmp.code.size (s.get 24#5 + 312#32) 552)
    (code24_3 : Apart Image.KernelMemcpy.entry Image.KernelMemcpy.code.size (s.get 24#5 + 312#32) 552)
    (code24_4 : Apart Image.KernelRead.entry Image.KernelRead.code.size (s.get 24#5 + 312#32) 552)
    (apart2_24 : Apart (s.get 2#5 + 4294967024#32) 808 (s.get 24#5 + 312#32) 552)
    (also0 : (s.get 2#5 + 216#32).toNat % 4 = (s.get 24#5 + 312#32).toNat % 4)
    (also1 : (s.get 2#5 + 216#32).toNat % 4 = (s.get 24#5 + 568#32).toNat % 4)
    (hregions : KernelCalls.Regions s (s.get 2#5 - 32#32) (s.word (s.get 2#5 + 40#32)) (s.word (s.get 2#5 + 76#32)).toNat)
    (table2 : Apart (s.word (s.get 2#5 + 40#32)) (20 * (s.word (s.get 2#5 + 76#32)).toNat) (s.get 2#5 + 4294967024#32) 808) :
    Leads s fun u =>
      (Intact s ∧ Consistent tasks.val channels.val (answer current) last.val →
        (u.pc = 0x8000509e#32 ∧ WroteAll [1#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 19#5, 20#5, 22#5, 23#5, 27#5, 28#5, 29#5, 30#5, 31#5]
            [(s.get 2#5 + 376#32, 160), (s.get 2#5 + 4294967264#32, 32), (s.get 2#5 + 4294967024#32, 272), (s.get 2#5 + 216#32, 132), (s.get 24#5 + 848#32, 16), (s.get 2#5 + 12#32, 4), (s.get 2#5 + 60#32, 4)] s u ∧
          (∀ i, i < 160 → u.mem (s.get 2#5 + 376#32 + BitVec.ofNat 32 i) = s.mem (s.get 2#5 + 216#32 + BitVec.ofNat 32 i)) ∧
          u.get 19#5 = s.word (s.get 24#5 + 824#32) ∧
          u.get 23#5 = s.word (s.get 24#5 + 832#32) ∧
          u.get 27#5 = s.word (s.get 24#5 + 836#32)) ∨
        (u.pc = 0x80006488#32 ∧ (u.get 12#5 = 3#32 ∨ u.get 12#5 = 4#32))) ∧
      (¬ (Intact s ∧ Consistent tasks.val channels.val (answer current) last.val) → Halted u) := by
  refine Leads.then (resumes tasks channels current last s h) ?_
  rintro v ⟨hyes, hno⟩
  by_cases hc : Intact s ∧ Consistent tasks.val channels.val (answer current) last.val
  · obtain ⟨hpc, hw, h19, h22, h23, h27⟩ := hyes hc
    have e2 : v.get 2#5 = s.get 2#5 := hw.get (by decide)
    have e24 : v.get 24#5 = s.get 24#5 := hw.get (by decide)
    have hwin : WroteIn [1#5, 5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 19#5, 22#5, 23#5, 27#5] (s.get 2#5 + 4294967024#32) 808 s v := hw.within (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      repeat' apply And.intro
      all_goals bv_omega)
    have hk0 : v.word (s.get 2#5 + 40#32) = s.word (s.get 2#5 + 40#32) := hw.word _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      repeat' apply And.intro
      all_goals bv_omega)
    have hk1 : v.word (s.get 2#5 + 76#32) = s.word (s.get 2#5 + 76#32) := hw.word _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      repeat' apply And.intro
      all_goals bv_omega)
    refine Leads.then (onward v (h.loaded.wrote_in hwin code2) (hl0.wrote_in hwin code2_0) (hl1.wrote_in hwin code2_1) (hl2.wrote_in hwin code2_2) (hl3.wrote_in hwin code2_3) (h.read.wrote_in hwin code2_4) hpc (by simp only [e2, e24, hk0, hk1, BitVec.reduceAdd]; exact fit2) (by simp only [e2, e24, hk0, hk1, BitVec.reduceAdd]; exact room2) (by simp only [e2, e24, hk0, hk1, BitVec.reduceAdd]; exact fit24) (by simp only [e2, e24, hk0, hk1, BitVec.reduceAdd]; exact code2) (by simp only [e2, e24, hk0, hk1, BitVec.reduceAdd]; exact code2_0) (by simp only [e2, e24, hk0, hk1, BitVec.reduceAdd]; exact code2_1) (by simp only [e2, e24, hk0, hk1, BitVec.reduceAdd]; exact code2_2) (by simp only [e2, e24, hk0, hk1, BitVec.reduceAdd]; exact code2_3) (by simp only [e2, e24, hk0, hk1, BitVec.reduceAdd]; exact code2_4) (by simp only [e2, e24, hk0, hk1, BitVec.reduceAdd]; exact code24) (by simp only [e2, e24, hk0, hk1, BitVec.reduceAdd]; exact code24_0) (by simp only [e2, e24, hk0, hk1, BitVec.reduceAdd]; exact code24_1) (by simp only [e2, e24, hk0, hk1, BitVec.reduceAdd]; exact code24_2) (by simp only [e2, e24, hk0, hk1, BitVec.reduceAdd]; exact code24_3) (by simp only [e2, e24, hk0, hk1, BitVec.reduceAdd]; exact code24_4) (by simp only [e2, e24, hk0, hk1, BitVec.reduceAdd]; exact apart2_24) (by simp only [e2, e24, hk0, hk1, BitVec.reduceAdd]; exact also0) (by simp only [e2, e24, hk0, hk1, BitVec.reduceAdd]; exact also1) (by simp only [e2, hk0, hk1]; exact KernelCalls.Regions.kept (fun x hx => hwin.1 x (by have := table2.after; have := table2.before; bv_omega)) hregions) (by simp only [e2, e24, hk0, hk1, BitVec.reduceAdd]; exact table2)) ?_
    rintro u (⟨f0, f1, f2, f3, f4, j1, j5, j6, j7, j8, j9, j10, j11, j12, j13, j14, j15, j16, j17, j20, j22, j28, j29, j30, j31, hu, hcopy⟩ | ⟨hpc', hwhy⟩)
    · refine Leads.here ⟨fun _ => Or.inl ⟨by rw [hu]; rfl, ?_, ?_, ?_, ?_, ?_⟩, fun hn => absurd hc hn⟩
      · simp only [e2, e24, BitVec.reduceAdd] at hu
        rw [hu]
        exact WroteAll.then (ys := [1#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 20#5, 22#5, 28#5, 29#5, 30#5, 31#5]) (hw.more (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl; exacts [List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))])) (by wrote_all) (by decide) (by decide)
      · intro i hi
        have := hcopy i hi
        simp only [e2] at this
        rw [this]
        exact hw.1 _ fun p hp => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> (dsimp only; bv_omega)
      · rw [hu]; simp only [State.jump_get, State.set_get, State.patch_get, BitVec.reduceEq, ↓reduceIte]; exact h19
      · rw [hu]; simp only [State.jump_get, State.set_get, State.patch_get, BitVec.reduceEq, ↓reduceIte]; exact h23
      · rw [hu]; simp only [State.jump_get, State.set_get, State.patch_get, BitVec.reduceEq, ↓reduceIte]; exact h27
    · exact Leads.here ⟨fun _ => Or.inr ⟨hpc', hwhy⟩, fun hn => absurd hc hn⟩
  · exact Leads.here ⟨fun hy => absurd hy hc, hno⟩

#print axioms continues

end
end MC.Find.KernelTrap.Onward
