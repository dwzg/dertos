import MC.Image.IpcMemcpy
import MC.Proof.KernelMemset

/-! Moved by `tools/moved.py` from `MC/Proof/KernelMemcpy.lean` to the bytes of `IpcMemcpy`. -/

/-!
# The bytes of `memcpy` in a kernel image

`memcpy` comes with the compiler (`compiler_builtins`), as `memset` does,
and the kernel calls it in more than forty places. The theorem at the end
says what its 123 instructions do when the two areas lie alike in a word,
or are shorter than sixteen bytes: the `n` bytes from the address in `a1`
are at the address in `a0`, and nothing else in memory has changed.

The code copies single bytes up to a multiple of four, then words, then
the bytes that are left. What a loop of loads and stores leaves is said
with `State.copy`. For areas that do not lie alike in a word the code has
a fourth loop, which puts each word together from two; the theorem does
not cover it.
-/

open MC MC.Image.IpcMemcpy

namespace MC.Proof.IpcMemcpy

/-! ## The loops -/

/-- The first loop: `k + 1` bytes from the address in `a7` to the one in
`a6`, counted down in `a5`. -/
theorem head (k : Nat) : ∀ t : State, Loaded t.mem entry code → t.pc = 0x800067f6#32 →
    t.get 15#5 = BitVec.ofNat 32 (k + 1) → k + 1 < 2 ^ 32 →
    Apart entry code.size (t.get 16#5) (k + 1) →
    Apart (t.get 16#5) (k + 1) (t.get 17#5) (k + 1) →
    Leads t fun u => ∃ j5, u = (((((t.copy (t.get 16#5) (t.get 17#5) (k + 1)).set 5#5 j5).set
      15#5 0#32).set 16#5 (t.get 16#5 + BitVec.ofNat 32 (k + 1))).set 17#5
      (t.get 17#5 + BitVec.ofNat 32 (k + 1))).jump 0x80006806#32 := by
  induction k with
  | zero =>
    intro t hload hpc h15 _ hct hap
    walk_to 0x80006806#32
    arrive
    rw [State.low_byte, ← State.copy_store _ _ _ 0 hap.after, State.copy_zero]
    exact ⟨_, rfl⟩
  | succ k ih =>
    intro t hload hpc h15 hk hct hap
    mstep
    walk_to 0x800067f6#32
    refine Leads.then (ih _ (by is_loaded) (by tidy) (by tidy; bv_omega) (by omega)
      (by tidy; exact hct.of_part (by bv_omega))
      (by tidy; exact (hap.shift 1#32).less (by omega) (by omega))) ?_
    rintro u ⟨j5, rfl⟩
    arrive
    tidy
    rw [State.low_byte, State.copy_store _ _ _ _ hap.after,
      show 1#32 + BitVec.ofNat 32 (k + 1) = BitVec.ofNat 32 (k + 1 + 1) by bv_omega]
    exact ⟨_, rfl⟩

/-- The second loop: `m + 1` words from the address in `a6` to the one in
`a4`, up to the address in `a3`. -/
theorem words (m : Nat) : ∀ t : State, Loaded t.mem entry code → t.pc = 0x80006862#32 →
    t.get 13#5 = t.get 14#5 + BitVec.ofNat 32 (4 * (m + 1)) →
    (t.get 14#5).toNat + 4 * (m + 1) < 2 ^ 32 →
    Apart entry code.size (t.get 14#5) (4 * (m + 1)) →
    Apart (t.get 14#5) (4 * (m + 1)) (t.get 16#5) (4 * (m + 1)) →
    Leads t fun u => ∃ j17, u = ((((t.copy (t.get 14#5) (t.get 16#5) (4 * (m + 1))).set 14#5
      (t.get 13#5)).set 16#5 (t.get 16#5 + BitVec.ofNat 32 (4 * (m + 1)))).set 17#5
      j17).jump 0x80006940#32 := by
  induction m with
  | zero =>
    intro t hload hpc h13 hfit hct hap
    walk_to 0x80006940#32
    arrive
    tidy
    rw [← State.copy_put _ _ _ 0 (by have := hap.after; omega), State.copy_zero]
    exact ⟨_, rfl⟩
  | succ m ih =>
    intro t hload hpc h13 hfit hct hap
    mstep
    walk_to 0x80006862#32
    refine Leads.then (ih _ (by is_loaded) (by tidy) (by tidy; bv_omega) (by tidy; bv_omega)
      (by tidy; exact hct.of_part (by bv_omega))
      (by tidy; exact (hap.shift 4#32).less (by omega) (by omega))) ?_
    rintro u ⟨j17, rfl⟩
    arrive
    tidy
    rw [show 4#32 + BitVec.ofNat 32 (4 * (m + 1)) = BitVec.ofNat 32 (4 * (m + 1 + 1)) by bv_omega,
      State.copy_put _ _ _ _ (by have := hap.after; omega), show 4 * (m + 1) + 4 = 4 * (m + 1 + 1) by omega]
    exact ⟨_, rfl⟩

/-- The last loop: `k + 1` bytes from the address in `a1` to the one in
`a3`, counted down in `a2`. -/
theorem tail (k : Nat) : ∀ t : State, Loaded t.mem entry code → t.pc = 0x8000694c#32 →
    t.get 12#5 = BitVec.ofNat 32 (k + 1) → k + 1 < 2 ^ 32 →
    Apart entry code.size (t.get 13#5) (k + 1) →
    Apart (t.get 13#5) (k + 1) (t.get 11#5) (k + 1) →
    Leads t fun u => ∃ j14, u = (((((t.copy (t.get 13#5) (t.get 11#5) (k + 1)).set 11#5
      (t.get 11#5 + BitVec.ofNat 32 (k + 1))).set 12#5 0#32).set 13#5
      (t.get 13#5 + BitVec.ofNat 32 (k + 1))).set 14#5 j14).jump 0x8000695c#32 := by
  induction k with
  | zero =>
    intro t hload hpc h12 _ hct hap
    walk_to 0x8000695c#32
    arrive
    rw [State.low_byte, ← State.copy_store _ _ _ 0 hap.after, State.copy_zero]
    exact ⟨_, rfl⟩
  | succ k ih =>
    intro t hload hpc h12 hk hct hap
    mstep
    walk_to 0x8000694c#32
    refine Leads.then (ih _ (by is_loaded) (by tidy) (by tidy; bv_omega) (by omega)
      (by tidy; exact hct.of_part (by bv_omega))
      (by tidy; exact (hap.shift 1#32).less (by omega) (by omega))) ?_
    rintro u ⟨j14, rfl⟩
    arrive
    tidy
    rw [State.low_byte, State.copy_store _ _ _ _ hap.after,
      show 1#32 + BitVec.ofNat 32 (k + 1) = BitVec.ofNat 32 (k + 1 + 1) by bv_omega]
    exact ⟨_, rfl⟩

/-! ## The code around the loops -/

/-- The mask that rounds down to a multiple of four, on a number. -/
theorem whole (n : Nat) :
    BitVec.ofNat 32 n &&& 4294967292#32 = BitVec.ofNat 32 (4 * (n / 4)) := by
  rw [KernelMemset.round]; bv_omega

/-- The mask that leaves the remainder of a division by four, on a number. -/
theorem over (n : Nat) : BitVec.ofNat 32 n &&& 3#32 = BitVec.ofNat 32 (n % 4) := by
  have := KernelMemset.left (BitVec.ofNat 32 n)
  bv_omega

/-- From the first word to the end: `n` bytes to the address in `a4`, at
least one word of them, from an address that four divides. -/
theorem rest (t : State) (n : Nat) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x80006806#32)
    (hn : t.get 12#5 - t.get 13#5 = BitVec.ofNat 32 n) (hw : 4 ≤ n)
    (hal : (t.get 11#5 + t.get 13#5) &&& 3#32 = 0#32)
    (hfit : (t.get 14#5).toNat + n < 2 ^ 32) (hct : Apart entry code.size (t.get 14#5) n)
    (hap : Apart (t.get 14#5) n (t.get 11#5 + t.get 13#5) n) :
    Leads t fun u => ∃ j5 j11 j12 j13 j14 j15 j16 j17, u =
      ((((((((((t.copy (t.get 14#5) (t.get 11#5 + t.get 13#5) n).set 2#5 (t.get 2#5 + 16#32)).set
        5#5 j5).set 11#5 j11).set 12#5 j12).set 13#5 j13).set 14#5 j14).set 15#5 j15).set
        16#5 j16).set 17#5 j17).jump (t.get 1#5 &&& ~~~1#32) := by
  walk_to 0x80006862#32
  subst_vars
  rw [taken _ _ hal]
  walk_to 0x80006862#32
  subst_vars
  clear hn hal
  simp only [whole n]
  rw [taken _ _ (by bv_omega)]
  walk_to 0x80006862#32
  subst_vars
  have hm : n / 4 - 1 + 1 = n / 4 := by omega
  refine Leads.then (words (n / 4 - 1) _ (by is_loaded) (by tidy) (by tidy)
    (by tidy; omega) (by tidy; exact hct.of_part (by bv_omega))
    (by tidy; exact hap.less (by omega) (by omega))) ?_
  rintro u ⟨j17, rfl⟩
  tidy
  walk_to 0x80006948#32
  subst_vars
  simp only [over n]
  by_cases hr : n % 4 = 0
  · walk
    arrive
    rw [show 4 * (n / 4) = n by omega]
    exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  · walk_to 0x8000694c#32
    subst_vars
    refine Leads.then (tail (n % 4 - 1) _ (by is_loaded) (by tidy) (by tidy; congr 1; omega)
      (by omega) (by tidy; exact hct.of_part (by bv_omega))
      (by tidy; rw [← BitVec.add_assoc]; exact (hap.shift _).less (by omega) (by omega))) ?_
    rintro u ⟨j14, rfl⟩
    tidy
    walk
    arrive
    rw [show t.get 11#5 + (t.get 13#5 + BitVec.ofNat 32 (4 * (n / 4))) =
        t.get 11#5 + t.get 13#5 + BitVec.ofNat 32 (4 * (n / 4)) by rw [BitVec.add_assoc],
      State.copy_copy _ _ _ _ _ (by have := hap.after; omega),
      show 4 * (n / 4) + (n % 4 - 1 + 1) = n by omega]
    exact ⟨_, _, _, _, _, _, _, _, rfl⟩

/-! ## The whole function -/

/-- Six registers that were not written, said as written with what they
held. -/
theorem unwritten (x : State) (p : Word) :
    x.jump p = ((((((x.set 5#5 (x.get 5#5)).set 11#5 (x.get 11#5)).set 12#5 (x.get 12#5)).set
      15#5 (x.get 15#5)).set 16#5 (x.get 16#5)).set 17#5 (x.get 17#5)).jump p := by
  rw [State.set_same x 5#5 _ rfl, State.set_same x 11#5 _ rfl, State.set_same x 12#5 _ rfl,
    State.set_same x 15#5 _ rfl, State.set_same x 16#5 _ rfl, State.set_same x 17#5 _ rfl]

/-- **`memcpy` as bytes.** From the first of the 398 bytes the machine comes
to the return address, and the `n` bytes that were at the address in `a1`
are at the address in `a0`. Nine registers that a caller does not rely on
hold some value; nothing else has changed.

Assumed: the two areas do not overlap, the one that is written lies apart
from the code and ends below the top of the address space, and the areas
are shorter than sixteen bytes or lie alike in a word. -/
theorem memcpy_bytes (s : State) (n : Nat) (hload : Loaded s.mem entry code) (hpc : s.pc = entry)
    (hn : s.get 12#5 = BitVec.ofNat 32 n) (hfit : (s.get 10#5).toNat + n < 2 ^ 32)
    (hct : Apart entry code.size (s.get 10#5) n) (hap : Apart (s.get 10#5) n (s.get 11#5) n)
    (hal : n < 16 ∨ (s.get 10#5).toNat % 4 = (s.get 11#5).toNat % 4) :
    Leads s fun u => ∃ j5 j6 j11 j12 j13 j14 j15 j16 j17, u =
      ((((((((((s.copy (s.get 10#5) (s.get 11#5) n).set 5#5 j5).set 6#5 j6).set 11#5 j11).set
        12#5 j12).set 13#5 j13).set 14#5 j14).set 15#5 j15).set 16#5 j16).set 17#5 j17).jump
        (s.get 1#5 &&& ~~~1#32) := by
  replace hpc : s.pc = 0x800067d2#32 := hpc
  by_cases hsmall : n < 16
  · cases n with
    | zero =>
      walk
      arrive
      rw [State.copy_zero, unwritten]
      tidy
      rw [State.set_same s 2#5 _ rfl]
      exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    | succ m =>
      walk_to 0x8000694c#32
      subst_vars
      refine Leads.then (tail m _ (by is_loaded) (by tidy) (by tidy) (by omega)
        (by tidy) (by tidy)) ?_
      rintro u ⟨j14, rfl⟩
      tidy
      walk
      arrive
      rw [unwritten]
      tidy
      rw [State.set_same _ 2#5 _ (State.copy_get _ _ _ _ _)]
      exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  · have hal := hal.resolve_left hsmall
    obtain ⟨h, e, h4⟩ : ∃ h, (0#32 - s.get 10#5) &&& 3#32 = BitVec.ofNat 32 h ∧ h < 4 :=
      ⟨((0#32 - s.get 10#5) &&& 3#32).toNat, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq],
        by rw [KernelMemset.left]; omega⟩
    have hk : (s.get 11#5 + BitVec.ofNat 32 h) &&& 3#32 = 0#32 := by
      have h1 := KernelMemset.left (0#32 - s.get 10#5)
      rw [e] at h1
      apply BitVec.eq_of_toNat_eq
      rw [KernelMemset.left]
      clear hload hct hap hn e
      bv_omega
    by_cases h0 : h = 0
    · subst h0
      walk_to 0x80006806#32
      subst_vars
      rw [e, passed _ _ (by bv_omega)]
      refine Leads.then (rest _ n (by is_loaded) (by tidy) (by tidy; bv_omega) (by omega)
        (by tidy; simpa using hk) (by tidy) (by tidy) (by tidy)) ?_
      rintro u ⟨j5, j11, j12, j13, j14, j15, j16, j17, rfl⟩
      refine Leads.here ?_
      tidy
      rw [State.set_same _ 2#5 _ (State.copy_get _ _ _ _ _)]
      exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    · walk_to 0x800067f6#32
      subst_vars
      rw [e, taken _ _ (by bv_omega)]
      walk_to 0x800067f6#32
      subst_vars
      refine Leads.then (head (h - 1) _ (by is_loaded) (by tidy) (by tidy; congr 1; omega)
        (by omega) (by tidy; exact hct.less (Nat.le_refl _) (by omega))
        (by tidy; exact hap.less (by omega) (by omega))) ?_
      rintro u ⟨j5, rfl⟩
      tidy
      rw [show h - 1 + 1 = h by omega]
      refine Leads.then (rest _ (n - h) (by is_loaded) (by tidy) (by tidy; bv_omega)
        (by omega) (by tidy) (by tidy; bv_omega)
        (by tidy; exact hct.of_part (by bv_omega))
        (by tidy; exact (hap.shift _).less (by omega) (by omega))) ?_
      rintro u ⟨j5, j11, j12, j13, j14, j15, j16, j17, rfl⟩
      refine Leads.here ?_
      tidy
      rw [State.copy_copy _ _ _ _ _ (by have := hap.after; omega), show h + (n - h) = n by omega,
        State.set_same _ 2#5 _ (State.copy_get _ _ _ _ _)]
      exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩

/-- As for `memset`: fewer than sixteen bytes that end exactly at the top
of the address space are not copied. The code compares the first address
with the one after the last, which has come round to zero. -/
theorem nothing_at_the_top (s : State) (n : Nat) (hload : Loaded s.mem entry code)
    (hpc : s.pc = entry) (hn : s.get 12#5 = BitVec.ofNat 32 n) (h0 : 0 < n) (hsmall : n < 16)
    (htop : (s.get 10#5).toNat + n = 2 ^ 32) :
    Leads s fun u => u.mem = s.mem ∧ u.pc = s.get 1#5 &&& ~~~1#32 := by
  replace hpc : s.pc = 0x800067d2#32 := hpc
  walk
  arrive

end MC.Proof.IpcMemcpy

#print axioms MC.Proof.IpcMemcpy.memcpy_bytes
#print axioms MC.Proof.IpcMemcpy.nothing_at_the_top
