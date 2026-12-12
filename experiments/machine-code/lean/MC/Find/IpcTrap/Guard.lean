import MC.Proof.IpcTrapLoops
import MC.Find.IpcTrap.Onward
import MC.Find.Twice
import MC.Find.Frame
import MC.Find.Meets
import DeRTOS.Proofs.Config

/-!
# From the end of `check` to where the guard of the entry's `match` has decided

Written by `tools/guard.py`. From 0x80005128, where the theorem of
`tools/onward.py` leaves the entry, the code saves the registers of the
task that ran, if one did, and calls `stack_holds` of the core, which the
compiler put into the guard. `idle`: where no task ran (the register of the
task holds 4294967295), the machine comes to 0x8000513e. `holds`: where a
task ran, it comes to 0x800051ee if the model's `stack_holds` answers true and to
0x80005250 if false. `computes` joins that with `stack_holds_spec`; `guard`
says both cases of the number kept for the task that ran. Each says which
registers and which bytes the code wrote.
-/

set_option linter.unusedVariables false
set_option maxRecDepth 8000
set_option maxHeartbeats 64000000

open MC MC.Image.IpcTrap MC.Proof
open Aeneas Aeneas.Std dertos_core dertos_core.config DeRTOS.Spec

namespace MC.Find.IpcTrap.Guard

theorem row0 (c b : Word) (n : Nat) (h : c.toNat = n) :
    b + BitVec.ofNat 32 (48 * n) = c <<< 4 + c <<< 5 + b := by
  subst h; bv_omega

theorem row1 (c b : Word) (n : Nat) (h : c.toNat = n) :
    b + BitVec.ofNat 32 (20 * n) = c <<< 4 + c <<< 2 + b := by
  subst h; bv_omega

set_option hygiene false in
/-- A side condition of a call or the loop, from the windows. -/
local macro "beside" : tactic => `(tactic| first
  | (tidy; done)
  | ((try tidy); (try simp only [hrow]); first
    | (constructor <;> (clear * - fit2 fit19; bv_omega))
    | (refine Apart.of_part code2 ?_; clear * - fit2 fit19 hin; bv_omega)
    | (refine Apart.of_part copy2 ?_; clear * - fit2 fit19 hin; bv_omega)
    | (refine Apart.of_part code19 ?_; clear * - fit2 fit19 hin; bv_omega)
    | (refine Apart.of_part copy19 ?_; clear * - fit2 fit19 hin; bv_omega)
    | (refine Apart.part (Apart.symm from0_2 (by decide)) ?_ ?_ <;> (clear * - fit2 fit19 hin; first | decide | bv_omega))
    | (refine Apart.part (Apart.symm from0_19 (by decide)) ?_ ?_ <;> (clear * - fit2 fit19 hin; first | decide | bv_omega))
    | (refine Apart.part (Apart.symm tasks_2 (by decide)) ?_ ?_ <;> (clear * - fit2 fit19 hin; first | decide | bv_omega))
    | (refine Apart.part (Apart.symm tasks_19 (by decide)) ?_ ?_ <;> (clear * - fit2 fit19 hin; first | decide | bv_omega))
    | (refine Apart.part (Apart.symm regions_2 (by decide)) ?_ ?_ <;> (clear * - fit2 fit19 hin; first | decide | bv_omega))
    | (refine Apart.part (Apart.symm regions_19 (by decide)) ?_ ?_ <;> (clear * - fit2 fit19 hin; first | decide | bv_omega))
    | (refine Apart.of_part (Apart.part apart2_19 ?_ ?_) ?_ <;> (clear * - fit2 fit19 hin; first | decide | bv_omega))
    | (refine Apart.of_part (Apart.part (Apart.symm apart2_19 (by decide)) ?_ ?_) ?_ <;> (clear * - fit2 fit19 hin; first | decide | bv_omega))
    | (clear * - fit2 fit19 hin also0 also1; bv_omega)
    | (unfold Steps; clear * -; bv_omega)))

set_option hygiene false in
/-- A word that the code reads, which nothing on the way wrote. -/
local macro "outside" : tactic => `(tactic| first
  | (constructor <;> (clear * - fit2 fit19; bv_omega))
  | (refine Apart.word_out apart2_19 ?_ ?_ <;> ((try simp only [hrow]); clear * - fit2 fit19 hin; bv_omega))
  | (refine Apart.put_out apart2_19 ?_ ?_ <;> ((try simp only [hrow]); clear * - fit2 fit19 hin; bv_omega))
  | (refine Apart.word_out (Apart.symm apart2_19 (by decide)) ?_ ?_ <;> ((try simp only [hrow]); clear * - fit2 fit19 hin; bv_omega))
  | (refine Apart.put_out (Apart.symm apart2_19 (by decide)) ?_ ?_ <;> ((try simp only [hrow]); clear * - fit2 fit19 hin; bv_omega))
  | (refine Apart.word_out a0_2 ?_ ?_ <;> ((try simp only [hrow]); clear * - fit2 fit19 hin; bv_omega))
  | (refine Apart.put_out a0_2 ?_ ?_ <;> ((try simp only [hrow]); clear * - fit2 fit19 hin; bv_omega))
  | (refine Apart.word_out a0_19 ?_ ?_ <;> ((try simp only [hrow]); clear * - fit2 fit19 hin; bv_omega))
  | (refine Apart.put_out a0_19 ?_ ?_ <;> ((try simp only [hrow]); clear * - fit2 fit19 hin; bv_omega))
  | (refine Apart.word_out a1_2 ?_ ?_ <;> ((try simp only [hrow]); clear * - fit2 fit19 hin; bv_omega))
  | (refine Apart.put_out a1_2 ?_ ?_ <;> ((try simp only [hrow]); clear * - fit2 fit19 hin; bv_omega))
  | (refine Apart.word_out a1_19 ?_ ?_ <;> ((try simp only [hrow]); clear * - fit2 fit19 hin; bv_omega))
  | (refine Apart.put_out a1_19 ?_ ?_ <;> ((try simp only [hrow]); clear * - fit2 fit19 hin; bv_omega))
  | fail)

set_option hygiene false in
local macro "wrote_some" : tactic => `(tactic| repeat (first
  | with_reducible exact WroteAll.none _ _ _
  | with_reducible refine WroteAll.jump ?_ _
  | ((with_reducible refine WroteAll.set ?_ ?hr _); case hr => decide)
  | ((with_reducible refine WroteAll.put ?_ _ _ (List.mem_cons_self ..) ?hb); case hb => ((try simp only [hrow]); clear * - fit2 fit19 hin; bv_omega))
  | ((with_reducible refine WroteAll.copy ?_ _ _ _ (List.mem_cons_self ..) ?hb); case hb => ((try simp only [hrow]); clear * - fit2 fit19 hin; bv_omega))
  | ((with_reducible refine WroteAll.patch ?_ _ _ _ (List.mem_cons_self ..) ?hb); case hb => ((try simp only [hrow]); clear * - fit2 fit19 hin; bv_omega))
  | ((with_reducible refine WroteAll.put ?_ _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ?hb); case hb => ((try simp only [hrow]); clear * - fit2 fit19 hin; bv_omega))
  | ((with_reducible refine WroteAll.copy ?_ _ _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ?hb); case hb => ((try simp only [hrow]); clear * - fit2 fit19 hin; bv_omega))
  | ((with_reducible refine WroteAll.patch ?_ _ _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ?hb); case hb => ((try simp only [hrow]); clear * - fit2 fit19 hin; bv_omega))
  | ((with_reducible refine WroteAll.put ?_ _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) ?hb); case hb => ((try simp only [hrow]); clear * - fit2 fit19 hin; bv_omega))
  | ((with_reducible refine WroteAll.copy ?_ _ _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) ?hb); case hb => ((try simp only [hrow]); clear * - fit2 fit19 hin; bv_omega))
  | ((with_reducible refine WroteAll.patch ?_ _ _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) ?hb); case hb => ((try simp only [hrow]); clear * - fit2 fit19 hin; bv_omega))
  | ((with_reducible refine WroteAll.put ?_ _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) ?hb); case hb => ((try simp only [hrow]); clear * - fit2 fit19 hin; bv_omega))
  | ((with_reducible refine WroteAll.copy ?_ _ _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) ?hb); case hb => ((try simp only [hrow]); clear * - fit2 fit19 hin; bv_omega))
  | ((with_reducible refine WroteAll.patch ?_ _ _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) ?hb); case hb => ((try simp only [hrow]); clear * - fit2 fit19 hin; bv_omega))
  | ((with_reducible refine WroteAll.put ?_ _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))) ?hb); case hb => ((try simp only [hrow]); clear * - fit2 fit19 hin; bv_omega))
  | ((with_reducible refine WroteAll.copy ?_ _ _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))) ?hb); case hb => ((try simp only [hrow]); clear * - fit2 fit19 hin; bv_omega))
  | ((with_reducible refine WroteAll.patch ?_ _ _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))) ?hb); case hb => ((try simp only [hrow]); clear * - fit2 fit19 hin; bv_omega))))

set_option hygiene false in
local macro "wrote_none" : tactic => `(tactic| repeat (first
  | with_reducible exact WroteAll.none _ _ _
  | with_reducible refine WroteAll.jump ?_ _
  | ((with_reducible refine WroteAll.set ?_ ?hr _); case hr => decide)
  | ((with_reducible refine WroteAll.put ?_ _ _ (List.mem_cons_self ..) ?hb); case hb => ((try simp only [hrow]); clear * - fit2 fit19; bv_omega))
  | ((with_reducible refine WroteAll.copy ?_ _ _ _ (List.mem_cons_self ..) ?hb); case hb => ((try simp only [hrow]); clear * - fit2 fit19; bv_omega))
  | ((with_reducible refine WroteAll.patch ?_ _ _ _ (List.mem_cons_self ..) ?hb); case hb => ((try simp only [hrow]); clear * - fit2 fit19; bv_omega))
  | ((with_reducible refine WroteAll.put ?_ _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ?hb); case hb => ((try simp only [hrow]); clear * - fit2 fit19; bv_omega))
  | ((with_reducible refine WroteAll.copy ?_ _ _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ?hb); case hb => ((try simp only [hrow]); clear * - fit2 fit19; bv_omega))
  | ((with_reducible refine WroteAll.patch ?_ _ _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ?hb); case hb => ((try simp only [hrow]); clear * - fit2 fit19; bv_omega))
  | ((with_reducible refine WroteAll.put ?_ _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) ?hb); case hb => ((try simp only [hrow]); clear * - fit2 fit19; bv_omega))
  | ((with_reducible refine WroteAll.copy ?_ _ _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) ?hb); case hb => ((try simp only [hrow]); clear * - fit2 fit19; bv_omega))
  | ((with_reducible refine WroteAll.patch ?_ _ _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) ?hb); case hb => ((try simp only [hrow]); clear * - fit2 fit19; bv_omega))
  | ((with_reducible refine WroteAll.put ?_ _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) ?hb); case hb => ((try simp only [hrow]); clear * - fit2 fit19; bv_omega))
  | ((with_reducible refine WroteAll.copy ?_ _ _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) ?hb); case hb => ((try simp only [hrow]); clear * - fit2 fit19; bv_omega))
  | ((with_reducible refine WroteAll.patch ?_ _ _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) ?hb); case hb => ((try simp only [hrow]); clear * - fit2 fit19; bv_omega))
  | ((with_reducible refine WroteAll.put ?_ _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))) ?hb); case hb => ((try simp only [hrow]); clear * - fit2 fit19; bv_omega))
  | ((with_reducible refine WroteAll.copy ?_ _ _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))) ?hb); case hb => ((try simp only [hrow]); clear * - fit2 fit19; bv_omega))
  | ((with_reducible refine WroteAll.patch ?_ _ _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))) ?hb); case hb => ((try simp only [hrow]); clear * - fit2 fit19; bv_omega))))

set_option hygiene false in
/-- What is left of a way once the model's result and the words read are known. -/
local macro "close" : tactic => `(tactic| (
  try simp only [BitVec.lt_def, BitVec.le_def, BitVec.toNat_add, Nat.not_lt, Nat.not_le, BitVec.toNat_eq] at *
  repeat' (split at *)
  all_goals (try simp only [BitVec.toNat_ofNat, BitVec.reduceXOr, BitVec.reduceAnd, BitVec.zero_xor,
    BitVec.and_zero, BitVec.zero_and, decide_eq_true_eq, BitVec.reduceEq, BitVec.lt_def, BitVec.toNat_add, Nat.not_lt] at *)
  all_goals (first | rfl | (exfalso; omega) | (simp only [Bool.false_eq_true, Bool.true_eq_false, not_true_eq_false, not_false_eq_true] at *; done))))

/-- Where no task ran. -/
theorem idle (tasks : Slice config.TaskConfig) (regions : Slice config.Region) (low : Std.U64) (s : State) (hnone : s.get 24#5 = 4294967295#32)
    (hload : Loaded s.mem entry code)
    (hcopy : Loaded s.mem Image.IpcMemcpy.entry Image.IpcMemcpy.code)
    (hpc : s.pc = 0x80005128#32)
    (hlen_tasks : tasks.val.length = 5)
    (htasks : ∀ j (h : j < tasks.val.length),
      (s.word (s.word (s.get 2#5 + 32#32) + BitVec.ofNat 32 (48 * j) + 36#32)).toNat = tasks.val[j].stack.val)
    (hlen_regions : (s.word (s.get 2#5 + 68#32)).toNat = regions.val.length)
    (hregions : ∀ j (h : j < regions.val.length),
      (s.word (s.word (s.get 2#5 + 36#32) + BitVec.ofNat 32 (20 * j) + 8#32)).toNat = regions.val[j].base.val ∧
      (s.word (s.word (s.get 2#5 + 36#32) + BitVec.ofNat 32 (20 * j) + 12#32)).toNat = regions.val[j].size.val)
    (hlow : low.val = (s.word (s.get 2#5 + 24#32)).toNat)
    (fit2 : (s.get 2#5).toNat + 740 < 2 ^ 32)
    (fit19 : (s.get 19#5).toNat + 1832 < 2 ^ 32)
    (code2 : Apart entry code.size (s.get 2#5 + 24#32) 716)
    (copy2 : Apart Image.IpcMemcpy.entry Image.IpcMemcpy.code.size (s.get 2#5 + 24#32) 716)
    (code19 : Apart entry code.size (s.get 19#5 + 552#32) (256 * 5))
    (copy19 : Apart Image.IpcMemcpy.entry Image.IpcMemcpy.code.size (s.get 19#5 + 552#32) (256 * 5))
    (apart2_19 : Apart (s.get 2#5 + 24#32) 716 (s.get 19#5 + 552#32) (256 * 5))
    (from0_2 : Apart (s.word (s.get 2#5 + 40#32)) 128 (s.get 2#5 + 24#32) 716)
    (from0_19 : Apart (s.word (s.get 2#5 + 40#32)) 128 (s.get 19#5 + 552#32) (256 * 5))
    (tasks_2 : Apart (s.word (s.get 2#5 + 32#32)) (48 * tasks.val.length) (s.get 2#5 + 24#32) 716)
    (tasks_19 : Apart (s.word (s.get 2#5 + 32#32)) (48 * tasks.val.length) (s.get 19#5 + 552#32) (256 * 5))
    (regions_2 : Apart (s.word (s.get 2#5 + 36#32)) (20 * regions.val.length) (s.get 2#5 + 24#32) 716)
    (regions_19 : Apart (s.word (s.get 2#5 + 36#32)) (20 * regions.val.length) (s.get 19#5 + 552#32) (256 * 5))
    (also0 : (s.word (s.get 2#5 + 40#32)).toNat % 4 = (s.get 19#5 + 552#32).toNat % 4)
    (also1 : (s.get 2#5 + 616#32).toNat % 4 = (s.get 19#5 + 680#32).toNat % 4) :
    Leads s fun u => Reached 0x8000513e#32 [10#5] [(s.get 2#5 + 52#32, 8), (s.get 2#5 + 72#32, 4)] s u := by
  walk_all 0x8000513e#32, 0x8000516c#32, 0x800051ee#32, 0x80005250#32, 0x800067d2#32
  all_goals (
    arrive
    refine ⟨?_, ?_⟩
    · simp only [State.jump_pc]
    · wrote_none)

#print axioms idle

/-- Where a task ran: the machine goes where the model's result says. -/
theorem holds (tasks : Slice config.TaskConfig) (regions : Slice config.Region) (tid : Std.Usize) (low : Std.U64) (s : State) (hsome : s.get 24#5 ≠ 4294967295#32) (htid : (s.get 24#5).toNat = tid.val)
    (hload : Loaded s.mem entry code)
    (hcopy : Loaded s.mem Image.IpcMemcpy.entry Image.IpcMemcpy.code)
    (hpc : s.pc = 0x80005128#32)
    (hlen_tasks : tasks.val.length = 5)
    (htasks : ∀ j (h : j < tasks.val.length),
      (s.word (s.word (s.get 2#5 + 32#32) + BitVec.ofNat 32 (48 * j) + 36#32)).toNat = tasks.val[j].stack.val)
    (hlen_regions : (s.word (s.get 2#5 + 68#32)).toNat = regions.val.length)
    (hregions : ∀ j (h : j < regions.val.length),
      (s.word (s.word (s.get 2#5 + 36#32) + BitVec.ofNat 32 (20 * j) + 8#32)).toNat = regions.val[j].base.val ∧
      (s.word (s.word (s.get 2#5 + 36#32) + BitVec.ofNat 32 (20 * j) + 12#32)).toNat = regions.val[j].size.val)
    (hlow : low.val = (s.word (s.get 2#5 + 24#32)).toNat)
    (fit2 : (s.get 2#5).toNat + 740 < 2 ^ 32)
    (fit19 : (s.get 19#5).toNat + 1832 < 2 ^ 32)
    (code2 : Apart entry code.size (s.get 2#5 + 24#32) 716)
    (copy2 : Apart Image.IpcMemcpy.entry Image.IpcMemcpy.code.size (s.get 2#5 + 24#32) 716)
    (code19 : Apart entry code.size (s.get 19#5 + 552#32) (256 * 5))
    (copy19 : Apart Image.IpcMemcpy.entry Image.IpcMemcpy.code.size (s.get 19#5 + 552#32) (256 * 5))
    (apart2_19 : Apart (s.get 2#5 + 24#32) 716 (s.get 19#5 + 552#32) (256 * 5))
    (from0_2 : Apart (s.word (s.get 2#5 + 40#32)) 128 (s.get 2#5 + 24#32) 716)
    (from0_19 : Apart (s.word (s.get 2#5 + 40#32)) 128 (s.get 19#5 + 552#32) (256 * 5))
    (tasks_2 : Apart (s.word (s.get 2#5 + 32#32)) (48 * tasks.val.length) (s.get 2#5 + 24#32) 716)
    (tasks_19 : Apart (s.word (s.get 2#5 + 32#32)) (48 * tasks.val.length) (s.get 19#5 + 552#32) (256 * 5))
    (regions_2 : Apart (s.word (s.get 2#5 + 36#32)) (20 * regions.val.length) (s.get 2#5 + 24#32) 716)
    (regions_19 : Apart (s.word (s.get 2#5 + 36#32)) (20 * regions.val.length) (s.get 19#5 + 552#32) (256 * 5))
    (also0 : (s.word (s.get 2#5 + 40#32)).toNat % 4 = (s.get 19#5 + 552#32).toNat % 4)
    (also1 : (s.get 2#5 + 616#32).toNat % 4 = (s.get 19#5 + 680#32).toNat % 4) :
    Gen.Returns (config.stack_holds tasks regions tid low low) fun r => Leads s fun u => Reached (if r then 0x800051ee#32 else 0x80005250#32) [1#5, 5#5, 6#5, 8#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 20#5, 23#5] [(s.get 2#5 + 52#32, 8), (s.get 2#5 + 72#32, 4), (s.get 2#5 + 216#32, 124), (s.get 2#5 + 616#32, 124), (s.get 19#5 + 552#32 + BitVec.ofNat 32 (256 * tid.val), 256)] s u := by
  unfold config.stack_holds config.limit
  repeat' first
    | simp only [bind_ok, lift, eq_self, Bool.true_eq_false, Bool.false_eq_true]
    | split
    | (with_reducible refine Gen.Returns.bind (index_returns _ _) fun _ hb => ?_
       obtain ⟨hb, rfl⟩ := hb)
  all_goals (
    first
      | (refine Gen.Returns.bind (add_returns _ _) fun i3 hi3 => Gen.Returns.ok_iff.mpr ?_)
      | refine Gen.Returns.ok_iff.mpr ?_
    simp only [UScalar.lt_equiv, UScalar.le_equiv, Nat.not_lt, Nat.not_le, U32.cast_U64_val_eq, Slice.len_val, Slice.length] at *
    by_cases hin : tid.val < 5
    · have hrow : ∀ d, s.get 24#5 <<< 8 + (s.get 19#5 + d) =
          s.get 19#5 + d + BitVec.ofNat 32 (256 * tid.val) := by
        intro d; rw [← htid]; clear * -; bv_omega
      walk_all 0x8000513e#32, 0x8000516c#32, 0x800051ee#32, 0x80005250#32, 0x800067d2#32
      iterate 8 (
        ways_at 0x800067d2#32 => (
          unname
          first
            | (refine Leads.then (IpcMemcpy.memcpy_bytes _ 124 ?hload ?hpc ?hn ?hfit ?hct ?hap ?hal) ?_
               case hn => (tidy; done))
            | (refine Leads.then (IpcMemcpy.memcpy_bytes _ 128 ?hload ?hpc ?hn ?hfit ?hct ?hap ?hal) ?_
               case hn => (tidy; done))
          case hload => is_loaded
          case hpc => (simp only [State.jump_pc]; rfl)
          case hfit => beside
          case hct => beside
          case hap => beside
          case hal => (right; beside)
          rintro u ⟨m5, m6, m11, m12, m13, m14, m15, m16, m17, rfl⟩
          settle
          all_goals walk_all 0x8000513e#32, 0x8000516c#32, 0x800051ee#32, 0x80005250#32, 0x800067d2#32)
        ways_at 0x8000516c#32 => (
          unname
          refine Leads.then (IpcTrapLoops.loop_8000516c 30 _ ?hl ?hp ?hs ?ha) ?_
          case hl => is_loaded
          case hp => tidy
          case hs => beside
          case ha => beside
          rintro u ⟨f0, j8, j11, j13, j14, rfl⟩
          settle
          all_goals walk_all 0x8000513e#32, 0x8000516c#32, 0x800051ee#32, 0x80005250#32, 0x800067d2#32))
      all_goals (
        arrive
        refine ⟨?_, ?_⟩
        · simp only [State.jump_pc]
          by_cases i0 : tid.val < tasks.val.length
          · have e0_stack := htasks _ i0
            have a0_2 := MC.Find.Apart.row tasks_2 i0
            have a0_19 := MC.Find.Apart.row tasks_19 i0
            rw [row0 _ _ _ htid] at e0_stack a0_2 a0_19
            by_cases i1 : (tasks.val[tid.val]'i0).stack.val < regions.val.length
            · obtain ⟨e1_base, e1_size⟩ := hregions _ i1
              have a1_2 := MC.Find.Apart.row regions_2 i1
              have a1_19 := MC.Find.Apart.row regions_19 i1
              rw [row1 _ _ _ e0_stack] at e1_base e1_size a1_2 a1_19
              try simp (disch := outside) only [State.put_word_ne, State.copy_word_ne, State.patch_word_ne] at *
              close
            · try simp (disch := outside) only [State.put_word_ne, State.copy_word_ne, State.patch_word_ne] at *
              close
          · try simp (disch := outside) only [State.put_word_ne, State.copy_word_ne, State.patch_word_ne] at *
            close
        · wrote_some)
    · walk_all 0x8000513e#32, 0x8000516c#32, 0x800051ee#32, 0x80005250#32, 0x800067d2#32
      iterate 8 (
        ways_at 0x800067d2#32 => (
          unname
          first
            | (refine Leads.then (IpcMemcpy.memcpy_bytes _ 124 ?hload ?hpc ?hn ?hfit ?hct ?hap ?hal) ?_
               case hn => (tidy; done))
            | (refine Leads.then (IpcMemcpy.memcpy_bytes _ 128 ?hload ?hpc ?hn ?hfit ?hct ?hap ?hal) ?_
               case hn => (tidy; done))
          case hload => is_loaded
          case hpc => (simp only [State.jump_pc]; rfl)
          case hfit => beside
          case hct => beside
          case hap => beside
          case hal => (right; beside)
          rintro u ⟨m5, m6, m11, m12, m13, m14, m15, m16, m17, rfl⟩
          settle
          all_goals walk_all 0x8000513e#32, 0x8000516c#32, 0x800051ee#32, 0x80005250#32, 0x800067d2#32)
        ways_at 0x8000516c#32 => (
          unname
          refine Leads.then (IpcTrapLoops.loop_8000516c 30 _ ?hl ?hp ?hs ?ha) ?_
          case hl => is_loaded
          case hp => tidy
          case hs => beside
          case ha => beside
          rintro u ⟨f0, j8, j11, j13, j14, rfl⟩
          settle
          all_goals walk_all 0x8000513e#32, 0x8000516c#32, 0x800051ee#32, 0x80005250#32, 0x800067d2#32))
      all_goals (
        arrive
        refine ⟨?_, ?_⟩
        · simp only [State.jump_pc]
          by_cases i0 : tid.val < tasks.val.length
          · have e0_stack := htasks _ i0
            have a0_2 := MC.Find.Apart.row tasks_2 i0
            have a0_19 := MC.Find.Apart.row tasks_19 i0
            rw [row0 _ _ _ htid] at e0_stack a0_2 a0_19
            by_cases i1 : (tasks.val[tid.val]'i0).stack.val < regions.val.length
            · obtain ⟨e1_base, e1_size⟩ := hregions _ i1
              have a1_2 := MC.Find.Apart.row regions_2 i1
              have a1_19 := MC.Find.Apart.row regions_19 i1
              rw [row1 _ _ _ e0_stack] at e1_base e1_size a1_2 a1_19
              try simp (disch := outside) only [State.put_word_ne, State.copy_word_ne, State.patch_word_ne] at *
              close
            · try simp (disch := outside) only [State.put_word_ne, State.copy_word_ne, State.patch_word_ne] at *
              close
          · try simp (disch := outside) only [State.put_word_ne, State.copy_word_ne, State.patch_word_ne] at *
            close
        · wrote_some))

#print axioms holds

/-- The same, joined with the specification of `stack_holds`. -/
theorem computes (tasks : Slice config.TaskConfig) (regions : Slice config.Region) (tid : Std.Usize) (low : Std.U64) (s : State) (hsome : s.get 24#5 ≠ 4294967295#32) (htid : (s.get 24#5).toNat = tid.val)
    (hload : Loaded s.mem entry code)
    (hcopy : Loaded s.mem Image.IpcMemcpy.entry Image.IpcMemcpy.code)
    (hpc : s.pc = 0x80005128#32)
    (hlen_tasks : tasks.val.length = 5)
    (htasks : ∀ j (h : j < tasks.val.length),
      (s.word (s.word (s.get 2#5 + 32#32) + BitVec.ofNat 32 (48 * j) + 36#32)).toNat = tasks.val[j].stack.val)
    (hlen_regions : (s.word (s.get 2#5 + 68#32)).toNat = regions.val.length)
    (hregions : ∀ j (h : j < regions.val.length),
      (s.word (s.word (s.get 2#5 + 36#32) + BitVec.ofNat 32 (20 * j) + 8#32)).toNat = regions.val[j].base.val ∧
      (s.word (s.word (s.get 2#5 + 36#32) + BitVec.ofNat 32 (20 * j) + 12#32)).toNat = regions.val[j].size.val)
    (hlow : low.val = (s.word (s.get 2#5 + 24#32)).toNat)
    (fit2 : (s.get 2#5).toNat + 740 < 2 ^ 32)
    (fit19 : (s.get 19#5).toNat + 1832 < 2 ^ 32)
    (code2 : Apart entry code.size (s.get 2#5 + 24#32) 716)
    (copy2 : Apart Image.IpcMemcpy.entry Image.IpcMemcpy.code.size (s.get 2#5 + 24#32) 716)
    (code19 : Apart entry code.size (s.get 19#5 + 552#32) (256 * 5))
    (copy19 : Apart Image.IpcMemcpy.entry Image.IpcMemcpy.code.size (s.get 19#5 + 552#32) (256 * 5))
    (apart2_19 : Apart (s.get 2#5 + 24#32) 716 (s.get 19#5 + 552#32) (256 * 5))
    (from0_2 : Apart (s.word (s.get 2#5 + 40#32)) 128 (s.get 2#5 + 24#32) 716)
    (from0_19 : Apart (s.word (s.get 2#5 + 40#32)) 128 (s.get 19#5 + 552#32) (256 * 5))
    (tasks_2 : Apart (s.word (s.get 2#5 + 32#32)) (48 * tasks.val.length) (s.get 2#5 + 24#32) 716)
    (tasks_19 : Apart (s.word (s.get 2#5 + 32#32)) (48 * tasks.val.length) (s.get 19#5 + 552#32) (256 * 5))
    (regions_2 : Apart (s.word (s.get 2#5 + 36#32)) (20 * regions.val.length) (s.get 2#5 + 24#32) 716)
    (regions_19 : Apart (s.word (s.get 2#5 + 36#32)) (20 * regions.val.length) (s.get 19#5 + 552#32) (256 * 5))
    (also0 : (s.word (s.get 2#5 + 40#32)).toNat % 4 = (s.get 19#5 + 552#32).toNat % 4)
    (also1 : (s.get 2#5 + 616#32).toNat % 4 = (s.get 19#5 + 680#32).toNat % 4) :
    config.stack_holds tasks regions tid low low ⦃ r => (r = true ↔ StackHolds tasks.val regions.val tid.val low.val low.val) ∧ Leads s fun u => Reached (if r then 0x800051ee#32 else 0x80005250#32) [1#5, 5#5, 6#5, 8#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 20#5, 23#5] [(s.get 2#5 + 52#32, 8), (s.get 2#5 + 72#32, 4), (s.get 2#5 + 216#32, 124), (s.get 2#5 + 616#32, 124), (s.get 19#5 + 552#32 + BitVec.ofNat 32 (256 * tid.val), 256)] s u ⦄ :=
  MC.Find.meets (DeRTOS.Proofs.stack_holds_spec tasks regions tid low low) (holds tasks regions tid low s hsome htid hload hcopy hpc hlen_tasks htasks hlen_regions hregions hlow fit2 fit19 code2 copy2 code19 copy19 apart2_19 from0_2 from0_19 tasks_2 tasks_19 regions_2 regions_19 also0 also1)

#print axioms computes

/-- Both cases of the number kept for the task that ran. -/
theorem guard (tasks : Slice config.TaskConfig) (regions : Slice config.Region) (low : Std.U64) (current : Option Std.Usize) (s : State)
    (hcur : OrNone 4294967295#32 (s.get 24#5) current)
    (hload : Loaded s.mem entry code)
    (hcopy : Loaded s.mem Image.IpcMemcpy.entry Image.IpcMemcpy.code)
    (hpc : s.pc = 0x80005128#32)
    (hlen_tasks : tasks.val.length = 5)
    (htasks : ∀ j (h : j < tasks.val.length),
      (s.word (s.word (s.get 2#5 + 32#32) + BitVec.ofNat 32 (48 * j) + 36#32)).toNat = tasks.val[j].stack.val)
    (hlen_regions : (s.word (s.get 2#5 + 68#32)).toNat = regions.val.length)
    (hregions : ∀ j (h : j < regions.val.length),
      (s.word (s.word (s.get 2#5 + 36#32) + BitVec.ofNat 32 (20 * j) + 8#32)).toNat = regions.val[j].base.val ∧
      (s.word (s.word (s.get 2#5 + 36#32) + BitVec.ofNat 32 (20 * j) + 12#32)).toNat = regions.val[j].size.val)
    (hlow : low.val = (s.word (s.get 2#5 + 24#32)).toNat)
    (fit2 : (s.get 2#5).toNat + 740 < 2 ^ 32)
    (fit19 : (s.get 19#5).toNat + 1832 < 2 ^ 32)
    (code2 : Apart entry code.size (s.get 2#5 + 24#32) 716)
    (copy2 : Apart Image.IpcMemcpy.entry Image.IpcMemcpy.code.size (s.get 2#5 + 24#32) 716)
    (code19 : Apart entry code.size (s.get 19#5 + 552#32) (256 * 5))
    (copy19 : Apart Image.IpcMemcpy.entry Image.IpcMemcpy.code.size (s.get 19#5 + 552#32) (256 * 5))
    (apart2_19 : Apart (s.get 2#5 + 24#32) 716 (s.get 19#5 + 552#32) (256 * 5))
    (from0_2 : Apart (s.word (s.get 2#5 + 40#32)) 128 (s.get 2#5 + 24#32) 716)
    (from0_19 : Apart (s.word (s.get 2#5 + 40#32)) 128 (s.get 19#5 + 552#32) (256 * 5))
    (tasks_2 : Apart (s.word (s.get 2#5 + 32#32)) (48 * tasks.val.length) (s.get 2#5 + 24#32) 716)
    (tasks_19 : Apart (s.word (s.get 2#5 + 32#32)) (48 * tasks.val.length) (s.get 19#5 + 552#32) (256 * 5))
    (regions_2 : Apart (s.word (s.get 2#5 + 36#32)) (20 * regions.val.length) (s.get 2#5 + 24#32) 716)
    (regions_19 : Apart (s.word (s.get 2#5 + 36#32)) (20 * regions.val.length) (s.get 19#5 + 552#32) (256 * 5))
    (also0 : (s.word (s.get 2#5 + 40#32)).toNat % 4 = (s.get 19#5 + 552#32).toNat % 4)
    (also1 : (s.get 2#5 + 616#32).toNat % 4 = (s.get 19#5 + 680#32).toNat % 4) :
    match current with
    | none => Leads s fun u => Reached 0x8000513e#32 [10#5] [(s.get 2#5 + 52#32, 8), (s.get 2#5 + 72#32, 4)] s u
    | some tid => config.stack_holds tasks regions tid low low ⦃ r => (r = true ↔ StackHolds tasks.val regions.val tid.val low.val low.val) ∧ Leads s fun u => Reached (if r then 0x800051ee#32 else 0x80005250#32) [1#5, 5#5, 6#5, 8#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 20#5, 23#5] [(s.get 2#5 + 52#32, 8), (s.get 2#5 + 72#32, 4), (s.get 2#5 + 216#32, 124), (s.get 2#5 + 616#32, 124), (s.get 19#5 + 552#32 + BitVec.ofNat 32 (256 * tid.val), 256)] s u ⦄ := by
  cases current with
  | none => exact idle tasks regions low s hcur hload hcopy hpc hlen_tasks htasks hlen_regions hregions hlow fit2 fit19 code2 copy2 code19 copy19 apart2_19 from0_2 from0_19 tasks_2 tasks_19 regions_2 regions_19 also0 also1
  | some tid => exact computes tasks regions tid low s hcur.1 hcur.2 hload hcopy hpc hlen_tasks htasks hlen_regions hregions hlow fit2 fit19 code2 copy2 code19 copy19 apart2_19 from0_2 from0_19 tasks_2 tasks_19 regions_2 regions_19 also0 also1

#print axioms guard

end MC.Find.IpcTrap.Guard
