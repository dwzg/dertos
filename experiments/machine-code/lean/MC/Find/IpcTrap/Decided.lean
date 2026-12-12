import MC.Find.IpcTrap.Onward
import MC.Find.IpcTrap.Guard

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

open MC MC.Find MC.Image.IpcTrap MC.Proof
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config DeRTOS.Spec DeRTOS.Proofs MC.Find.IpcTrap.ReadConsistent MC.Find.IpcTrap.Onward

namespace MC.Find.IpcTrap.Decided

set_option hygiene false in
/-- A word that the guard reads, which the code before did not write. -/
local macro "carried" : tactic => `(tactic| first
  | (simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
     refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
     all_goals first
      | (clear * - fit2 room2 fit2'; bv_omega)
      | (refine Apart.word_out r_tasks_code2 ?_ ?_ <;> (clear * - fit2 room2 fit2'; bv_omega))
      | (refine Apart.word_out r_tasks_code19 ?_ ?_ <;> (clear * - fit2 room2 fit2'; bv_omega))
      | (refine Apart.word_out r_regions_code2 ?_ ?_ <;> (clear * - fit2 room2 fit2'; bv_omega))
      | (refine Apart.word_out r_regions_code19 ?_ ?_ <;> (clear * - fit2 room2 fit2'; bv_omega))
      | (refine Apart.word_out apart2_19 ?_ ?_ <;> (clear * - fit2 room2 fit2'; bv_omega))
      | (refine Apart.word_out (Apart.symm apart2_19 (by decide)) ?_ ?_ <;> (clear * - fit2 room2 fit2'; bv_omega)))
  | fail)

/-- From the first read: where the values are intact and the state is
consistent, the machine enters the halt, or comes where the guard says
for each case of the task that ran; where not, it halts. -/
theorem decided (tasks : Slice task.Task) (channels : Slice config.Channel) (current : Option Std.Usize) (last : Std.U64) (tasks' : Slice config.TaskConfig) (regions : Slice config.Region) (low : Std.U64) (s : State) (h : Before tasks channels current last s)
    (hl0 : Loaded s.mem Image.IpcCheck.entry Image.IpcCheck.code)
    (hl1 : Loaded s.mem Image.IpcGet.entry Image.IpcGet.code)
    (hl2 : Loaded s.mem Image.IpcMemcmp.entry Image.IpcMemcmp.code)
    (hl3 : Loaded s.mem Image.IpcMemcpy.entry Image.IpcMemcpy.code)
    (fit2 : (s.get 2#5).toNat + 1256 < 2 ^ 32)
    (room2 : 272 ≤ (s.get 2#5).toNat)
    (code2 : Apart entry code.size (s.get 2#5 + 4294967024#32) 1528)
    (code2_0 : Apart Image.IpcCheck.entry Image.IpcCheck.code.size (s.get 2#5 + 4294967024#32) 1528)
    (code2_1 : Apart Image.IpcGet.entry Image.IpcGet.code.size (s.get 2#5 + 4294967024#32) 1528)
    (code2_2 : Apart Image.IpcMemcmp.entry Image.IpcMemcmp.code.size (s.get 2#5 + 4294967024#32) 1528)
    (code2_3 : Apart Image.IpcMemcpy.entry Image.IpcMemcpy.code.size (s.get 2#5 + 4294967024#32) 1528)
    (code2_4 : Apart Image.IpcRead.entry Image.IpcRead.code.size (s.get 2#5 + 4294967024#32) 1528)
    (code19 : Apart entry code.size (0x80100228#32) 1320)
    (code19_0 : Apart Image.IpcCheck.entry Image.IpcCheck.code.size (0x80100228#32) 1320)
    (code19_1 : Apart Image.IpcGet.entry Image.IpcGet.code.size (0x80100228#32) 1320)
    (code19_2 : Apart Image.IpcMemcmp.entry Image.IpcMemcmp.code.size (0x80100228#32) 1320)
    (code19_3 : Apart Image.IpcMemcpy.entry Image.IpcMemcpy.code.size (0x80100228#32) 1320)
    (code19_4 : Apart Image.IpcRead.entry Image.IpcRead.code.size (0x80100228#32) 1320)
    (apart2_19 : Apart (s.get 2#5 + 4294967024#32) 1528 (0x80100228#32) 1320)
    (also0 : (s.get 2#5 + 216#32).toNat % 4 = (0x80100228#32).toNat % 4)
    (also1 : (s.get 2#5 + 216#32).toNat % 4 = (0x80100328#32).toNat % 4)
    (also2 : (s.get 2#5 + 216#32).toNat % 4 = (0x80100428#32).toNat % 4)
    (also3 : (s.get 2#5 + 216#32).toNat % 4 = (0x80100528#32).toNat % 4)
    (also4 : (s.get 2#5 + 216#32).toNat % 4 = (0x80100628#32).toNat % 4)
    (hregions : IpcCalls.Regions s (s.get 2#5 - 32#32) (s.word (s.get 2#5 + 36#32)) (s.word (s.get 2#5 + 68#32)).toNat)
    (table2 : Apart (s.word (s.get 2#5 + 36#32)) (20 * (s.word (s.get 2#5 + 68#32)).toNat) (s.get 2#5 + 4294967024#32) 1528)
    (hlen_tasks : tasks'.val.length = 5)
    (htasks : ∀ j (h : j < tasks'.val.length), (s.word (s.word (s.get 2#5 + 32#32) + BitVec.ofNat 32 (48 * j) + 36#32)).toNat = tasks'.val[j].stack.val)
    (hlen_regions : (s.word (s.get 2#5 + 68#32)).toNat = regions.val.length)
    (hregions' : ∀ j (h : j < regions.val.length), (s.word (s.word (s.get 2#5 + 36#32) + BitVec.ofNat 32 (20 * j) + 8#32)).toNat = regions.val[j].base.val ∧ (s.word (s.word (s.get 2#5 + 36#32) + BitVec.ofNat 32 (20 * j) + 12#32)).toNat = regions.val[j].size.val)
    (hlow : low.val = (s.word (s.get 2#5 + 24#32)).toNat)
    (fit2' : (s.get 2#5).toNat + 740 < 2 ^ 32)
    (code2' : Apart entry code.size (s.get 2#5 + 24#32) 716)
    (copy2 : Apart Image.IpcMemcpy.entry Image.IpcMemcpy.code.size (s.get 2#5 + 24#32) 716)
    (code19' : Apart entry code.size (0x80100228#32) (256 * 5))
    (copy19 : Apart Image.IpcMemcpy.entry Image.IpcMemcpy.code.size (0x80100228#32) (256 * 5))
    (apart2_19' : Apart (s.get 2#5 + 24#32) 716 (0x80100228#32) (256 * 5))
    (from0_2 : Apart (s.word (s.get 2#5 + 40#32)) 128 (s.get 2#5 + 24#32) 716)
    (from0_19 : Apart (s.word (s.get 2#5 + 40#32)) 128 (0x80100228#32) (256 * 5))
    (tasks_2 : Apart (s.word (s.get 2#5 + 32#32)) (48 * tasks'.val.length) (s.get 2#5 + 24#32) 716)
    (tasks_19 : Apart (s.word (s.get 2#5 + 32#32)) (48 * tasks'.val.length) (0x80100228#32) (256 * 5))
    (regions_2 : Apart (s.word (s.get 2#5 + 36#32)) (20 * regions.val.length) (s.get 2#5 + 24#32) 716)
    (regions_19 : Apart (s.word (s.get 2#5 + 36#32)) (20 * regions.val.length) (0x80100228#32) (256 * 5))
    (also0' : (s.word (s.get 2#5 + 40#32)).toNat % 4 = (0x80100228#32).toNat % 4)
    (also1' : (s.get 2#5 + 616#32).toNat % 4 = (0x801002a8#32).toNat % 4)
    (tasks_c2 : Apart (s.word (s.get 2#5 + 32#32)) (48 * tasks'.val.length) (s.get 2#5 + 4294967024#32) 1528)
    (tasks_c19 : Apart (s.word (s.get 2#5 + 32#32)) (48 * tasks'.val.length) (0x80100228#32) 1320)
    (regions_c2 : Apart (s.word (s.get 2#5 + 36#32)) (20 * regions.val.length) (s.get 2#5 + 4294967024#32) 1528)
    (regions_c19 : Apart (s.word (s.get 2#5 + 36#32)) (20 * regions.val.length) (0x80100228#32) 1320) :
    Leads s fun u =>
      (Intact s ∧ Consistent tasks.val channels.val (answer current) last.val →
        (u.pc = 0x800064e8#32 ∧ (u.get 12#5 = 3#32 ∨ u.get 12#5 = 4#32)) ∨
        (match current with
         | none => Reached 0x8000513e#32 [1#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 19#5, 20#5, 21#5, 23#5, 24#5, 25#5, 28#5, 29#5, 30#5, 31#5] ([(s.get 2#5 + 60#32, 4), (s.get 2#5 + 12#32, 4), (s.get 2#5 + 856#32, 400), (s.get 2#5 + 4294967264#32, 32), (s.get 2#5 + 4294967024#32, 272), (s.get 2#5 + 216#32, 132), (0x80100740#32, 16)] ++ [(s.get 2#5 + 52#32, 8), (s.get 2#5 + 72#32, 4)]) s u
         | some tid =>
           (StackHolds tasks'.val regions.val tid.val low.val low.val → Reached 0x800051ee#32 [1#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 19#5, 20#5, 21#5, 23#5, 24#5, 25#5, 28#5, 29#5, 30#5, 31#5] ([(s.get 2#5 + 60#32, 4), (s.get 2#5 + 12#32, 4), (s.get 2#5 + 856#32, 400), (s.get 2#5 + 4294967264#32, 32), (s.get 2#5 + 4294967024#32, 272), (s.get 2#5 + 216#32, 132), (0x80100740#32, 16)] ++ [(s.get 2#5 + 52#32, 8), (s.get 2#5 + 72#32, 4), (s.get 2#5 + 216#32, 124), (s.get 2#5 + 616#32, 124), (0x80100228#32 + BitVec.ofNat 32 (256 * tid.val), 256)]) s u) ∧
           (¬ (StackHolds tasks'.val regions.val tid.val low.val low.val) → Reached 0x80005250#32 [1#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 19#5, 20#5, 21#5, 23#5, 24#5, 25#5, 28#5, 29#5, 30#5, 31#5] ([(s.get 2#5 + 60#32, 4), (s.get 2#5 + 12#32, 4), (s.get 2#5 + 856#32, 400), (s.get 2#5 + 4294967264#32, 32), (s.get 2#5 + 4294967024#32, 272), (s.get 2#5 + 216#32, 132), (0x80100740#32, 16)] ++ [(s.get 2#5 + 52#32, 8), (s.get 2#5 + 72#32, 4), (s.get 2#5 + 216#32, 124), (s.get 2#5 + 616#32, 124), (0x80100228#32 + BitVec.ofNat 32 (256 * tid.val), 256)]) s u))) ∧
      (¬ (Intact s ∧ Consistent tasks.val channels.val (answer current) last.val) → Halted u) := by
  refine Leads.then (continues tasks channels current last s h hl0 hl1 hl2 hl3 fit2 room2 code2 code2_0 code2_1 code2_2 code2_3 code2_4 code19 code19_0 code19_1 code19_2 code19_3 code19_4 apart2_19 also0 also1 also2 also3 also4 hregions table2) ?_
  rintro v ⟨hyes, hno⟩
  by_cases hc : Intact s ∧ Consistent tasks.val channels.val (answer current) last.val
  · rcases hyes hc with ⟨hpc, hw, -, h19, h21, h24, h25⟩ | ⟨hpc, hwhy⟩
    · have e2 : v.get 2#5 = s.get 2#5 := hw.get (by decide)
      have hg := MC.Find.IpcTrap.Guard.guard tasks' regions low current v (by rw [h24]; exact h.current)
        (MC.Loaded.wrote_all h.loaded hw (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          repeat' apply And.intro
          all_goals first | (refine Apart.of_part code2 ?_; clear * - fit2 room2 fit2'; bv_omega) | (refine Apart.of_part code19 ?_; clear * - fit2 room2 fit2'; bv_omega)))
        (MC.Loaded.wrote_all hl3 hw (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          repeat' apply And.intro
          all_goals first | (refine Apart.of_part code2_3 ?_; clear * - fit2 room2 fit2'; bv_omega) | (refine Apart.of_part code19_3 ?_; clear * - fit2 room2 fit2'; bv_omega)))
        hpc
        (by
          first
            | exact hlen_tasks
            | (simp only [e2, h19, h21, h24, h25, BitVec.reduceAdd]; first | exact hlen_tasks | (simp (disch := carried) only [hw.word]; exact hlen_tasks)))
        (by
          intro j hj
          have r_tasks_code2 := MC.Find.Apart.row tasks_c2 hj
          have r_tasks_code19 := MC.Find.Apart.row tasks_c19 hj
          first
            | exact htasks j hj
            | (simp only [e2, h19, h21, h24, h25, BitVec.reduceAdd]; first | exact htasks j hj | (simp (disch := carried) only [hw.word]; exact htasks j hj)))
        (by
          first
            | exact hlen_regions
            | (simp only [e2, h19, h21, h24, h25, BitVec.reduceAdd]; first | exact hlen_regions | (simp (disch := carried) only [hw.word]; exact hlen_regions)))
        (by
          intro j hj
          have r_regions_code2 := MC.Find.Apart.row regions_c2 hj
          have r_regions_code19 := MC.Find.Apart.row regions_c19 hj
          first
            | exact hregions' j hj
            | (simp only [e2, h19, h21, h24, h25, BitVec.reduceAdd]; first | exact hregions' j hj | (simp (disch := carried) only [hw.word]; exact hregions' j hj)))
        (by
          first
            | exact hlow
            | (simp only [e2, h19, h21, h24, h25, BitVec.reduceAdd]; first | exact hlow | (simp (disch := carried) only [hw.word]; exact hlow)))
        (by
          first
            | exact fit2'
            | (simp only [e2, h19, h21, h24, h25, BitVec.reduceAdd]; first | exact fit2' | (simp (disch := carried) only [hw.word]; exact fit2')))
        (by simp only [e2, h19, h21, h24, h25, BitVec.reduceAdd]; decide)
        (by
          first
            | exact code2'
            | (simp only [e2, h19, h21, h24, h25, BitVec.reduceAdd]; first | exact code2' | (simp (disch := carried) only [hw.word]; exact code2')))
        (by
          first
            | exact copy2
            | (simp only [e2, h19, h21, h24, h25, BitVec.reduceAdd]; first | exact copy2 | (simp (disch := carried) only [hw.word]; exact copy2)))
        (by
          first
            | exact code19'
            | (simp only [e2, h19, h21, h24, h25, BitVec.reduceAdd]; first | exact code19' | (simp (disch := carried) only [hw.word]; exact code19')))
        (by
          first
            | exact copy19
            | (simp only [e2, h19, h21, h24, h25, BitVec.reduceAdd]; first | exact copy19 | (simp (disch := carried) only [hw.word]; exact copy19)))
        (by
          first
            | exact apart2_19'
            | (simp only [e2, h19, h21, h24, h25, BitVec.reduceAdd]; first | exact apart2_19' | (simp (disch := carried) only [hw.word]; exact apart2_19')))
        (by
          first
            | exact from0_2
            | (simp only [e2, h19, h21, h24, h25, BitVec.reduceAdd]; first | exact from0_2 | (simp (disch := carried) only [hw.word]; exact from0_2)))
        (by
          first
            | exact from0_19
            | (simp only [e2, h19, h21, h24, h25, BitVec.reduceAdd]; first | exact from0_19 | (simp (disch := carried) only [hw.word]; exact from0_19)))
        (by
          first
            | exact tasks_2
            | (simp only [e2, h19, h21, h24, h25, BitVec.reduceAdd]; first | exact tasks_2 | (simp (disch := carried) only [hw.word]; exact tasks_2)))
        (by
          first
            | exact tasks_19
            | (simp only [e2, h19, h21, h24, h25, BitVec.reduceAdd]; first | exact tasks_19 | (simp (disch := carried) only [hw.word]; exact tasks_19)))
        (by
          first
            | exact regions_2
            | (simp only [e2, h19, h21, h24, h25, BitVec.reduceAdd]; first | exact regions_2 | (simp (disch := carried) only [hw.word]; exact regions_2)))
        (by
          first
            | exact regions_19
            | (simp only [e2, h19, h21, h24, h25, BitVec.reduceAdd]; first | exact regions_19 | (simp (disch := carried) only [hw.word]; exact regions_19)))
        (by
          first
            | exact also0'
            | (simp only [e2, h19, h21, h24, h25, BitVec.reduceAdd]; first | exact also0' | (simp (disch := carried) only [hw.word]; exact also0')))
        (by
          first
            | exact also1'
            | (simp only [e2, h19, h21, h24, h25, BitVec.reduceAdd]; first | exact also1' | (simp (disch := carried) only [hw.word]; exact also1')))
      cases current with
      | none =>
        try dsimp only at hg
        refine Leads.then hg fun u hu => Leads.here ⟨fun _ => Or.inr ?_, fun hn => absurd hc hn⟩
        dsimp only
        unfold Reached at hu ⊢
        simp only [e2, h19, h21, h24, h25, BitVec.reduceAdd] at hu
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
          simp only [e2, h19, h21, h24, h25, BitVec.reduceAdd] at hu
          exact ⟨hu.1, WroteAll.then (hw.more (List.subset_append_left _ _)) (hu.2.more (List.subset_append_right _ _)) (by decide) (by decide)⟩
        · simp only [↓reduceIte] at hu
          refine ⟨fun _ => ?_, fun hn => absurd (hr1.mp rfl) hn⟩
          unfold Reached at hu ⊢
          simp only [e2, h19, h21, h24, h25, BitVec.reduceAdd] at hu
          exact ⟨hu.1, WroteAll.then (hw.more (List.subset_append_left _ _)) (hu.2.more (List.subset_append_right _ _)) (by decide) (by decide)⟩
    · exact Leads.here ⟨fun _ => Or.inl ⟨hpc, hwhy⟩, fun hn => absurd hc hn⟩
  · exact Leads.here ⟨fun hy => absurd hy hc, hno⟩

#print axioms decided

end MC.Find.IpcTrap.Decided
