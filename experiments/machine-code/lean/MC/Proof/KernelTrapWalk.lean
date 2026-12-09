import MC.Proof.KernelTrapLoops

/-!
# A walk through a piece of the kernel's entry, behind its loops

The theorems of `KernelTrapLoops.lean` are made by a tool. This file is
the first that uses them: a walk through 124 instructions of
`dertos_trap`, from 0x80004e26 to 0x80004f72, that passes five loops
without a word about what they compute. What it shows is that the machine
comes through, where it can come out, and what it can have changed on the
way; not what the code is for.

Read against the source, the piece is the check of the kernel's state at
every entry (`consistent` of the proven core, ADR 0010): three passes over
the table of tasks, one of them with a pass over the channels inside, and
the search for the task to run. That reading is no part of the theorems.
-/

set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

open MC MC.Image.KernelTrap

namespace MC.Proof.KernelTrapWalk

open KernelTrapLoops

/-- A count of eight bytes each, from `a` on: so many steps of 8. -/
theorem steps_of_count (a n : Word) (hn : n.toNat < 2 ^ 29) (h : ¬n = 0#32) :
    Steps a ((n <<< 3) + a) 8 (n.toNat - 1 + 1) := by
  unfold Steps
  bv_omega

/-- The loop at 0x80004ea8, which has the loop at 0x80004ec6 inside, and
for which the tool has no theorem for that reason. It goes round once or
twice, by a flag in `t0` (twice where the entry comes to it, with the flag
clear), and each time through the inner loop or past it. The inner
loop counts from `a6` up to `a2`, if `s2` is not zero; that the two are so
many steps apart is used through `hs`, which the walk finds among the
facts at hand. -/
theorem loop_80004ea8 (k : Nat) (t : State) (hload : Loaded t.mem entry code)
    (hpc : t.pc = 0x80004ea8#32)
    (hs : ¬t.get 18#5 = 0#32 → Steps (t.get 16#5) (t.get 12#5) 8 (k + 1)) :
    Leads t fun u => ∃ j5 j8 j9 j10 j11 j13 j14 j15,
      u = ((((((((t.set 5#5 j5).set 8#5 j8).set 9#5 j9).set 10#5 j10).set 11#5 j11).set 13#5 j13).set
        14#5 j14).set 15#5 j15).jump 0x80004eec#32 := by
  walk_all 0x80004ec6#32, 0x80004eec#32
  iterate 2 (ways_at 0x80004ec6#32 => (
    refine Leads.then (loop_80004ec6 k _ (by is_loaded) (by tidy) (by tidy)) ?_
    rintro u ⟨j9, j10, j11, j14, rfl⟩
    walk_all 0x80004ec6#32, 0x80004eec#32))
  all_goals (arrive; exact ⟨_, _, _, _, _, _, _, _,
    by only_wrote ([5#5, 8#5, 9#5, 10#5, 11#5, 13#5, 14#5, 15#5] : List Reg)⟩)

/-- From 0x80004e26 to 0x80004f72, or to 0x80005016 where the kernel gives
up: 124 instructions with five loops, one of them inside another. The
machine comes to one of the two places. Of the memory, only the 52 bytes
from byte 12 of the frame on can differ, and of the registers only `t0`,
`s0`, `s1` and `a0` to `a7`.

A table that the inner loop reads has eight bytes for each entry, and `s2`
holds how many there are: the walk assumes that they are fewer than
2 ^ 29, so that their bytes can be counted in a word. With more, the loop
over them would still end, but not after that many rounds, and `Steps`
does not say when. No table is that long. -/
theorem checked (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x80004e26#32)
    (hcount : (t.get 18#5).toNat < 2 ^ 29)
    (hcode : Apart entry code.size (t.get 2#5 + 12#32) 52) :
    Leads t fun u => ∃ f j5 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 p,
      u = ((((((((((((t.patch (t.get 2#5 + 12#32) 52 f).set 5#5 j5).set 8#5 j8).set 9#5 j9).set 10#5 j10).set
        11#5 j11).set 12#5 j12).set 13#5 j13).set 14#5 j14).set 15#5 j15).set 16#5 j16).set 17#5 j17).jump p ∧
      (p = 0x80004f72#32 ∨ p = 0x80005016#32) := by
  refine Leads.then (loop_80004e2e t hload hpc) ?_
  rintro u ⟨j5, j8, j9, j10, j11, j12, j13, j14, j15, j16, j17, rfl⟩
  walk_all 0x80004ea8#32, 0x80005016#32
  ways_at 0x80004ea8#32 => (
    refine Leads.then (loop_80004ea8 ((t.get 18#5).toNat - 1) _ (by is_loaded) (by tidy)
      (fun h => by tidy; subst_vars; exact steps_of_count _ _ hcount h)) ?_
    rintro u ⟨j5, j8, j9, j10, j11, j13, j14, j15, rfl⟩
    walk_all 0x80004ef8#32, 0x80005016#32)
  ways_at 0x80004ef8#32 => (
    refine Leads.then (loop_80004ef8 1 _ (by is_loaded) (by tidy) (by tidy; unfold Steps; bv_omega)) ?_
    rintro u ⟨j9, j10, j11, j13, j14, j15, rfl⟩
    walk_all 0x80004f2a#32, 0x80005016#32)
  ways_at 0x80004f2a#32 => (
    refine Leads.then (loop_80004f36 _ (by is_loaded) (by tidy)) ?_
    rintro u ⟨j8, j9, j10, j11, j12, j13, j14, j15, j16, rfl⟩)
  all_goals (arrive; exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _,
    by only_wrote ([5#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5] : List Reg) in
      t.get 2#5 + 12#32, 52,
    by first | exact Or.inl rfl | exact Or.inr rfl⟩)

#print axioms loop_80004ea8
#print axioms checked

end MC.Proof.KernelTrapWalk
