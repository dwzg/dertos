import MC.Find.KernelTrap.Onward
import MC.Find.KernelTrap.Guard

/-!
# From the reads of the check's arguments to where the guard has decided

Written by `tools/decided.py`: `continues` of `tools/onward.py`, then
`guard` of `tools/guard.py` where it begins. What the guard assumes is
assumed of the start, with the registers put in that the code before
leaves alone or names the value of, and carried across that code: the
words it reads lie apart from the areas written, the tables apart from
the windows (one assumption for each table and window).
-/

set_option linter.unusedVariables false
set_option maxRecDepth 8000
set_option maxHeartbeats 6400000

open MC MC.Find MC.Image.KernelTrap MC.Proof
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config DeRTOS.Spec DeRTOS.Proofs MC.Find.KernelTrap.ReadConsistent MC.Find.KernelTrap.Onward

namespace MC.Find.KernelTrap.Decided

set_option hygiene false in
/-- A word that the guard reads, which the code before did not write. -/
local macro "carried" : tactic => `(tactic| first
  | (simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
     refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
     all_goals first
      | (clear * - fit2 room2 fit24 fit2' fit24'; bv_omega)
      | (refine Apart.word_out r_tasks_code2 ?_ ?_ <;> (clear * - fit2 room2 fit24 fit2' fit24'; bv_omega))
      | (refine Apart.word_out r_tasks_code24 ?_ ?_ <;> (clear * - fit2 room2 fit24 fit2' fit24'; bv_omega))
      | (refine Apart.word_out r_regions_code2 ?_ ?_ <;> (clear * - fit2 room2 fit24 fit2' fit24'; bv_omega))
      | (refine Apart.word_out r_regions_code24 ?_ ?_ <;> (clear * - fit2 room2 fit24 fit2' fit24'; bv_omega))
      | (refine Apart.word_out apart2_24 ?_ ?_ <;> (clear * - fit2 room2 fit24 fit2' fit24'; bv_omega))
      | (refine Apart.word_out (Apart.symm apart2_24 (by decide)) ?_ ?_ <;> (clear * - fit2 room2 fit24 fit2' fit24'; bv_omega)))
  | fail)

/-- From the first read: where the values are intact and the state is
consistent, the machine enters the halt, or comes where the guard says
for each case of the task that ran; where not, it halts. -/
theorem decided (tasks : Slice task.Task) (channels : Slice config.Channel) (current : Option Std.Usize) (last : Std.U64) (tasks' : Slice config.TaskConfig) (regions : Slice config.Region) (low : Std.U64) (s : State) (h : Before tasks channels current last s)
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
    (table2 : Apart (s.word (s.get 2#5 + 40#32)) (20 * (s.word (s.get 2#5 + 76#32)).toNat) (s.get 2#5 + 4294967024#32) 808)
    (hlen_tasks : tasks'.val.length = 2)
    (htasks : ∀ j (h : j < tasks'.val.length), (s.word (s.word (s.get 2#5 + 36#32) + BitVec.ofNat 32 (48 * j) + 36#32)).toNat = tasks'.val[j].stack.val)
    (hlen_regions : (s.word (s.get 2#5 + 76#32)).toNat = regions.val.length)
    (hregions' : ∀ j (h : j < regions.val.length), (s.word (s.word (s.get 2#5 + 40#32) + BitVec.ofNat 32 (20 * j) + 8#32)).toNat = regions.val[j].base.val ∧ (s.word (s.word (s.get 2#5 + 40#32) + BitVec.ofNat 32 (20 * j) + 12#32)).toNat = regions.val[j].size.val)
    (hlow : low.val = (s.word (s.get 2#5 + 24#32)).toNat)
    (fit2' : (s.get 2#5).toNat + 1052 < 2 ^ 32)
    (fit24' : (s.get 24#5).toNat + 824 < 2 ^ 32)
    (code2' : Apart entry code.size (s.get 2#5 + 24#32) 1028)
    (copy2 : Apart Image.KernelMemcpy.entry Image.KernelMemcpy.code.size (s.get 2#5 + 24#32) 1028)
    (code24' : Apart entry code.size (s.get 24#5 + 312#32) (256 * 2))
    (copy24 : Apart Image.KernelMemcpy.entry Image.KernelMemcpy.code.size (s.get 24#5 + 312#32) (256 * 2))
    (apart2_24' : Apart (s.get 2#5 + 24#32) 1028 (s.get 24#5 + 312#32) (256 * 2))
    (from0_2 : Apart (s.word (s.get 2#5 + 44#32)) 128 (s.get 2#5 + 24#32) 1028)
    (from0_24 : Apart (s.word (s.get 2#5 + 44#32)) 128 (s.get 24#5 + 312#32) (256 * 2))
    (tasks_2 : Apart (s.word (s.get 2#5 + 36#32)) (48 * tasks'.val.length) (s.get 2#5 + 24#32) 1028)
    (tasks_24 : Apart (s.word (s.get 2#5 + 36#32)) (48 * tasks'.val.length) (s.get 24#5 + 312#32) (256 * 2))
    (regions_2 : Apart (s.word (s.get 2#5 + 40#32)) (20 * regions.val.length) (s.get 2#5 + 24#32) 1028)
    (regions_24 : Apart (s.word (s.get 2#5 + 40#32)) (20 * regions.val.length) (s.get 24#5 + 312#32) (256 * 2))
    (also0' : (s.word (s.get 2#5 + 44#32)).toNat % 4 = (s.get 24#5 + 312#32).toNat % 4)
    (also1' : (s.get 2#5 + 928#32).toNat % 4 = (s.get 24#5 + 440#32).toNat % 4)
    (tasks_c2 : Apart (s.word (s.get 2#5 + 36#32)) (48 * tasks'.val.length) (s.get 2#5 + 4294967024#32) 808)
    (tasks_c24 : Apart (s.word (s.get 2#5 + 36#32)) (48 * tasks'.val.length) (s.get 24#5 + 312#32) 552)
    (regions_c2 : Apart (s.word (s.get 2#5 + 40#32)) (20 * regions.val.length) (s.get 2#5 + 4294967024#32) 808)
    (regions_c24 : Apart (s.word (s.get 2#5 + 40#32)) (20 * regions.val.length) (s.get 24#5 + 312#32) 552) :
    Leads s fun u =>
      (Intact s ∧ Consistent tasks.val channels.val (answer current) last.val →
        (u.pc = 0x80006488#32 ∧ (u.get 12#5 = 3#32 ∨ u.get 12#5 = 4#32)) ∨
        (match current with
         | none => Reached 0x800050b0#32 [1#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 19#5, 20#5, 22#5, 23#5, 27#5, 28#5, 29#5, 30#5, 31#5] ([(s.get 2#5 + 376#32, 160), (s.get 2#5 + 4294967264#32, 32), (s.get 2#5 + 4294967024#32, 272), (s.get 2#5 + 216#32, 132), (s.get 24#5 + 848#32, 16), (s.get 2#5 + 12#32, 4), (s.get 2#5 + 60#32, 4)] ++ [(s.get 2#5 + 56#32, 4)]) s u
         | some tid =>
           (StackHolds tasks'.val regions.val tid.val low.val low.val → Reached 0x8000565e#32 [1#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 19#5, 20#5, 22#5, 23#5, 24#5, 27#5, 28#5, 29#5, 30#5, 31#5] ([(s.get 2#5 + 376#32, 160), (s.get 2#5 + 4294967264#32, 32), (s.get 2#5 + 4294967024#32, 272), (s.get 2#5 + 216#32, 132), (s.get 24#5 + 848#32, 16), (s.get 2#5 + 12#32, 4), (s.get 2#5 + 60#32, 4)] ++ [(s.get 2#5 + 56#32, 4), (s.get 2#5 + 216#32, 124), (s.get 2#5 + 928#32, 124), (s.get 24#5 + 312#32 + BitVec.ofNat 32 (256 * tid.val), 256)]) s u) ∧
           (¬ (StackHolds tasks'.val regions.val tid.val low.val low.val) → Reached 0x8000516a#32 [1#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 19#5, 20#5, 22#5, 23#5, 24#5, 27#5, 28#5, 29#5, 30#5, 31#5] ([(s.get 2#5 + 376#32, 160), (s.get 2#5 + 4294967264#32, 32), (s.get 2#5 + 4294967024#32, 272), (s.get 2#5 + 216#32, 132), (s.get 24#5 + 848#32, 16), (s.get 2#5 + 12#32, 4), (s.get 2#5 + 60#32, 4)] ++ [(s.get 2#5 + 56#32, 4), (s.get 2#5 + 216#32, 124), (s.get 2#5 + 928#32, 124), (s.get 24#5 + 312#32 + BitVec.ofNat 32 (256 * tid.val), 256)]) s u))) ∧
      (¬ (Intact s ∧ Consistent tasks.val channels.val (answer current) last.val) → Halted u) := by
  refine Leads.then (continues tasks channels current last s h hl0 hl1 hl2 hl3 fit2 room2 fit24 code2 code2_0 code2_1 code2_2 code2_3 code2_4 code24 code24_0 code24_1 code24_2 code24_3 code24_4 apart2_24 also0 also1 hregions table2) ?_
  rintro v ⟨hyes, hno⟩
  by_cases hc : Intact s ∧ Consistent tasks.val channels.val (answer current) last.val
  · rcases hyes hc with ⟨hpc, hw, -, h19, h23, h27⟩ | ⟨hpc, hwhy⟩
    · have e2 : v.get 2#5 = s.get 2#5 := hw.get (by decide)
      have e24 : v.get 24#5 = s.get 24#5 := hw.get (by decide)
      have hg := MC.Find.KernelTrap.Guard.guard tasks' regions low current v (by rw [h19]; exact h.current)
        (MC.Loaded.wrote_all h.loaded hw (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          repeat' apply And.intro
          all_goals first | (refine Apart.of_part code2 ?_; clear * - fit2 room2 fit24 fit2' fit24'; bv_omega) | (refine Apart.of_part code24 ?_; clear * - fit2 room2 fit24 fit2' fit24'; bv_omega)))
        (MC.Loaded.wrote_all hl3 hw (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          repeat' apply And.intro
          all_goals first | (refine Apart.of_part code2_3 ?_; clear * - fit2 room2 fit24 fit2' fit24'; bv_omega) | (refine Apart.of_part code24_3 ?_; clear * - fit2 room2 fit24 fit2' fit24'; bv_omega)))
        hpc
        (by
          first
            | exact hlen_tasks
            | (simp only [e2, e24, h19, h23, h27, BitVec.reduceAdd]; first | exact hlen_tasks | (simp (disch := carried) only [hw.word]; exact hlen_tasks)))
        (by
          intro j hj
          have r_tasks_code2 := MC.Find.Apart.row tasks_c2 hj
          have r_tasks_code24 := MC.Find.Apart.row tasks_c24 hj
          first
            | exact htasks j hj
            | (simp only [e2, e24, h19, h23, h27, BitVec.reduceAdd]; first | exact htasks j hj | (simp (disch := carried) only [hw.word]; exact htasks j hj)))
        (by
          first
            | exact hlen_regions
            | (simp only [e2, e24, h19, h23, h27, BitVec.reduceAdd]; first | exact hlen_regions | (simp (disch := carried) only [hw.word]; exact hlen_regions)))
        (by
          intro j hj
          have r_regions_code2 := MC.Find.Apart.row regions_c2 hj
          have r_regions_code24 := MC.Find.Apart.row regions_c24 hj
          first
            | exact hregions' j hj
            | (simp only [e2, e24, h19, h23, h27, BitVec.reduceAdd]; first | exact hregions' j hj | (simp (disch := carried) only [hw.word]; exact hregions' j hj)))
        (by
          first
            | exact hlow
            | (simp only [e2, e24, h19, h23, h27, BitVec.reduceAdd]; first | exact hlow | (simp (disch := carried) only [hw.word]; exact hlow)))
        (by
          first
            | exact fit2'
            | (simp only [e2, e24, h19, h23, h27, BitVec.reduceAdd]; first | exact fit2' | (simp (disch := carried) only [hw.word]; exact fit2')))
        (by
          first
            | exact fit24'
            | (simp only [e2, e24, h19, h23, h27, BitVec.reduceAdd]; first | exact fit24' | (simp (disch := carried) only [hw.word]; exact fit24')))
        (by
          first
            | exact code2'
            | (simp only [e2, e24, h19, h23, h27, BitVec.reduceAdd]; first | exact code2' | (simp (disch := carried) only [hw.word]; exact code2')))
        (by
          first
            | exact copy2
            | (simp only [e2, e24, h19, h23, h27, BitVec.reduceAdd]; first | exact copy2 | (simp (disch := carried) only [hw.word]; exact copy2)))
        (by
          first
            | exact code24'
            | (simp only [e2, e24, h19, h23, h27, BitVec.reduceAdd]; first | exact code24' | (simp (disch := carried) only [hw.word]; exact code24')))
        (by
          first
            | exact copy24
            | (simp only [e2, e24, h19, h23, h27, BitVec.reduceAdd]; first | exact copy24 | (simp (disch := carried) only [hw.word]; exact copy24)))
        (by
          first
            | exact apart2_24'
            | (simp only [e2, e24, h19, h23, h27, BitVec.reduceAdd]; first | exact apart2_24' | (simp (disch := carried) only [hw.word]; exact apart2_24')))
        (by
          first
            | exact from0_2
            | (simp only [e2, e24, h19, h23, h27, BitVec.reduceAdd]; first | exact from0_2 | (simp (disch := carried) only [hw.word]; exact from0_2)))
        (by
          first
            | exact from0_24
            | (simp only [e2, e24, h19, h23, h27, BitVec.reduceAdd]; first | exact from0_24 | (simp (disch := carried) only [hw.word]; exact from0_24)))
        (by
          first
            | exact tasks_2
            | (simp only [e2, e24, h19, h23, h27, BitVec.reduceAdd]; first | exact tasks_2 | (simp (disch := carried) only [hw.word]; exact tasks_2)))
        (by
          first
            | exact tasks_24
            | (simp only [e2, e24, h19, h23, h27, BitVec.reduceAdd]; first | exact tasks_24 | (simp (disch := carried) only [hw.word]; exact tasks_24)))
        (by
          first
            | exact regions_2
            | (simp only [e2, e24, h19, h23, h27, BitVec.reduceAdd]; first | exact regions_2 | (simp (disch := carried) only [hw.word]; exact regions_2)))
        (by
          first
            | exact regions_24
            | (simp only [e2, e24, h19, h23, h27, BitVec.reduceAdd]; first | exact regions_24 | (simp (disch := carried) only [hw.word]; exact regions_24)))
        (by
          first
            | exact also0'
            | (simp only [e2, e24, h19, h23, h27, BitVec.reduceAdd]; first | exact also0' | (simp (disch := carried) only [hw.word]; exact also0')))
        (by
          first
            | exact also1'
            | (simp only [e2, e24, h19, h23, h27, BitVec.reduceAdd]; first | exact also1' | (simp (disch := carried) only [hw.word]; exact also1')))
      cases current with
      | none =>
        try dsimp only at hg
        refine Leads.then hg fun u hu => Leads.here ⟨fun _ => Or.inr ?_, fun hn => absurd hc hn⟩
        dsimp only
        unfold Reached at hu ⊢
        simp only [e2, e24, h19, h23, h27, BitVec.reduceAdd] at hu
        exact ⟨hu.1, WroteAll.then (hw.more (List.subset_append_left _ _)) (hu.2.more (List.subset_append_right _ _)) (by decide) (by decide)⟩
      | some tid =>
        try dsimp only at hg
        obtain ⟨r, _, hr1, hr2⟩ := MC.Find.returned hg
        refine Leads.then hr2 fun u hu => Leads.here ⟨fun _ => Or.inr ?_, fun hn => absurd hc hn⟩
        dsimp only
        cases r
        · simp only [Bool.false_eq_true, ↓reduceIte] at hu
          refine ⟨fun hp => absurd (hr1.mpr hp) (by decide), fun _ => ?_⟩
          unfold Reached at hu ⊢
          simp only [e2, e24, h19, h23, h27, BitVec.reduceAdd] at hu
          exact ⟨hu.1, WroteAll.then (hw.more (List.subset_append_left _ _)) (hu.2.more (List.subset_append_right _ _)) (by decide) (by decide)⟩
        · simp only [↓reduceIte] at hu
          refine ⟨fun _ => ?_, fun hn => absurd (hr1.mp rfl) hn⟩
          unfold Reached at hu ⊢
          simp only [e2, e24, h19, h23, h27, BitVec.reduceAdd] at hu
          exact ⟨hu.1, WroteAll.then (hw.more (List.subset_append_left _ _)) (hu.2.more (List.subset_append_right _ _)) (by decide) (by decide)⟩
    · exact Leads.here ⟨fun _ => Or.inl ⟨hpc, hwhy⟩, fun hn => absurd hc hn⟩
  · exact Leads.here ⟨fun hy => absurd hy hc, hno⟩

#print axioms decided

end MC.Find.KernelTrap.Decided
