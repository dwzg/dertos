import MC.Proof.KernelTrapLoops

/-!
# Walks through pieces of the kernel's entry, behind its loops and calls

The theorems of `KernelTrapLoops.lean` are made by a tool. This file uses
them, in two walks written by hand, without a word about what the loops
compute. What a walk shows is that the machine comes through, where it
can come out, and what it can have changed on the way; not what the code
is for.

`checked` goes through 124 instructions of `dertos_trap`, from 0x80004e26
to 0x80004f72, and passes five loops, one of them inside another. Read
against the source, the piece is the check of the kernel's state at every
entry (`consistent` of the proven core, ADR 0010): three passes over the
table of tasks, one of them with a pass over the channels inside, and the
search for the task to run. That reading is no part of the theorems.

`entered` begins further up, at 0x80004bba, and goes on by `checked`: 325
instructions with seven loops. On its way are calls, one of them in a
loop; it passes them by the theorems of the functions in
`KernelCalls.lean`.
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

/-- From 0x80004e26 to 0x80004f72, or to 0x80005016 where the kernel gives
up: 124 instructions with five loops, one of them inside another. The
machine comes to one of the two places. Of the memory, only the 52 bytes
from byte 12 of the frame on can differ, and of the registers only `t0`,
`s0`, `s1` and `a0` to `a7`.

The loop at 0x80004ea8 has the loop at 0x80004ec6 inside. Its theorem
assumes, for the case that `s2` is not zero, that `a6` is so many steps of
eight below `a2`: what the inner loop counts. The walk shows that from
what it has passed. A table that the inner loop reads has eight bytes for
each entry, and `s2` holds how many there are: the walk assumes that they are fewer than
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
    refine Leads.then (loop_80004ea8 _ (by is_loaded) (by tidy) ((t.get 18#5).toNat - 1)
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
      [(t.get 2#5 + 12#32, 52)],
    by first | exact Or.inl rfl | exact Or.inr rfl⟩)

/-- The three pieces of code that the longer walk runs are none of the
bytes of an area: the entry, `memcpy` and `Kernel::read`. -/
def Outside (a : Word) (n : Nat) : Prop :=
  Apart entry code.size a n ∧ Apart Image.KernelMemcpy.entry Image.KernelMemcpy.code.size a n ∧
    Apart Image.KernelRead.entry Image.KernelRead.code.size a n

/-- From 0x80004bba to 0x80004f72: 325 instructions of the entry with
seven loops, and four calls on the way. One call of `memcpy` is in a loop
that goes round twice, which the walk passes by the tool's theorem of that
loop; `memcpy` is called twice more and `Kernel::read` once between the
loops, and the walk goes on behind each by the theorem of the function
(`KernelCalls.lean`). At 0x80004e26 it goes on by `checked`.

The machine comes to 0x80004f72, or to one of four places where the
kernel gives up: 0x80005016, 0x8000616e and 0x8000617c in the entry, and
0x8000431e in `Kernel::read`, from where that function calls the board's
`halt`. Of the memory, five areas can differ: 72 bytes and 317 bytes of
the frame, 96 bytes more of it that `memcpy` fills, 40 bytes at the
address in `s1` (the kernel's state), and 52 bytes at the address in
`s4`.

Assumed is what the theorems on the way assume, said of the state at the
start: the code is none of those bytes; the frame of 1104 bytes does not
run past the end of the memory; the stack pointer and the address in
`a1`, from which `memcpy` reads 96 bytes into the frame, are multiples of
four, and those 96 bytes are none of the bytes that it writes; and the
table that `checked` counts has fewer than 2 ^ 29 entries. -/
theorem entered (t : State) (hload : Loaded t.mem entry code)
    (hcopy : Loaded t.mem Image.KernelMemcpy.entry Image.KernelMemcpy.code)
    (hread : Loaded t.mem Image.KernelRead.entry Image.KernelRead.code)
    (hpc : t.pc = 0x80004bba#32)
    (hcount : (t.get 18#5).toNat < 2 ^ 29)
    (hframe : (t.get 2#5).toNat + 1104 ≤ 2 ^ 32)
    (hsp : (t.get 2#5).toNat % 4 = 0) (hfrom : (t.get 11#5).toNat % 4 = 0)
    (hsrc : Apart (t.get 2#5 + 928#32) 96 (t.get 11#5) 96)
    (h0 : Outside (t.get 2#5 + 12#32) 72)
    (h1 : Outside (t.get 9#5 + 112#32) 40)
    (h2 : Outside (t.get 2#5 + 216#32) 317)
    (h3 : Outside (t.get 2#5 + 928#32) 96)
    (h4 : Outside (t.get 20#5 + 24#32) 52) :
    Leads t fun u => ∃ f0 f1 f2 f3 f4 j1 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j19 j22 j23 j24 j27 j28 j29 j30 j31 p,
      u = ((((((((((((((((((((((((((((t.patch (t.get 2#5 + 12#32) 72 f0).patch (t.get 9#5 + 112#32) 40 f1).patch (t.get 2#5 + 216#32) 317 f2).patch (t.get 2#5 + 928#32) 96 f3).patch (t.get 20#5 + 24#32) 52 f4).set 1#5 j1).set 5#5 j5).set 6#5 j6).set 7#5 j7).set 8#5 j8).set 9#5 j9).set 10#5 j10).set 11#5 j11).set 12#5 j12).set 13#5 j13).set 14#5 j14).set 15#5 j15).set 16#5 j16).set 17#5 j17).set 19#5 j19).set 22#5 j22).set 23#5 j23).set 24#5 j24).set 27#5 j27).set 28#5 j28).set 29#5 j29).set 30#5 j30).set 31#5 j31).jump p ∧
      (p = 0x80004f72#32 ∨ p = 0x80005016#32 ∨ p = 0x8000616e#32 ∨ p = 0x8000617c#32 ∨ p = 0x8000431e#32) := by
  obtain ⟨c0, m0, r0⟩ := h0
  obtain ⟨c1, m1, r1⟩ := h1
  obtain ⟨c2, m2, r2⟩ := h2
  obtain ⟨c3, m3, r3⟩ := h3
  obtain ⟨c4, m4, r4⟩ := h4
  walk_all 0x800066f2#32, 0x8000617c#32
  ways_at 0x800066f2#32 => (
    refine Leads.then (KernelCalls.memcpy_passed _ 96 (by is_loaded) (by simp only [State.jump_pc]; rfl)
      (by side) (by tidy; clear * - hframe; bv_omega) (by side) (by side)
      (by tidy; clear * - hsp hfrom; right; bv_omega)) ?_
    rintro u ⟨g0, i5, i6, i11, i12, i13, i14, i15, i16, i17, rfl⟩
    settle
    refine Leads.then (loop_80004c2a _ (by is_loaded) (by tidy) (by is_loaded) (by side) (by side)
      (by tidy; clear * - hframe; bv_omega) (by tidy; clear * - hframe; bv_omega)) ?_
    rintro u ⟨f0, j1, j5, j6, j8, j9, j10, j11, j12, j13, j14, j15, j16, j17, j19, j22, j23, j24, j27, rfl⟩
    settle
    walk_all 0x800066f2#32
    refine Leads.then (KernelCalls.memcpy_passed _ 160 (by is_loaded) (by simp only [State.jump_pc]; rfl)
      (by side) (by tidy; clear * - hframe; bv_omega) (by side) (by side) (by side)) ?_
    rintro u ⟨g1, k5, k6, k11, k12, k13, k14, k15, k16, k17, rfl⟩
    settle
    refine Leads.then (loop_80004cb0 _ (by is_loaded) (by tidy) (by side) (by side)) ?_
    rintro u ⟨f0, f1, l1, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l22, l23, l24, l27, l28,
      l29, l30, l31, p, rfl, (rfl | rfl)⟩ <;> settle)
  ways_at 0x80004df2#32 => (
    walk_all 0x80004310#32, 0x8000616e#32)
  ways_at 0x80004310#32 => (
    refine Leads.then (KernelCalls.read_passed _ (by is_loaded) (by simp only [State.jump_pc]; rfl)) ?_
    rintro u ⟨i12, i13, p, rfl, (rfl | rfl)⟩ <;> settle)
  ways_at 0x80004e26#32 => (
    refine Leads.then (checked _ (by is_loaded) (by tidy) (by side) (by side)) ?_
    rintro u ⟨f, m5, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, p, rfl, (rfl | rfl)⟩ <;> settle)
  all_goals (arrive; exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    by only_wrote ([1#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 19#5, 22#5, 23#5, 24#5, 27#5, 28#5, 29#5, 30#5, 31#5] : List Reg) in
      [(t.get 2#5 + 12#32, 72), (t.get 9#5 + 112#32, 40), (t.get 2#5 + 216#32, 317), (t.get 2#5 + 928#32, 96), (t.get 20#5 + 24#32, 52)],
    by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl))
             | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩)

#print axioms checked
#print axioms entered

end MC.Proof.KernelTrapWalk
