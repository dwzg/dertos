import MC.Image.KernelMemset

/-!
# The bytes of `memset` in a kernel image

`memset` is not written in this repository: it comes with the compiler
(`compiler_builtins`), and its bytes are in every image. The theorem at
the end says what these 35 instructions do: the `n` bytes from the address
in `a0` hold the byte in `a1`, nothing else in memory has changed, and
`a0` is as it was.

The code has three loops that store: single bytes up to a multiple of
four, then words, then the bytes that are left. What a loop of stores
leaves is said with `State.fill`.
-/

open MC MC.Image.KernelMemset

namespace MC.Proof.KernelMemset

/-! ## The loops -/

/-- The first loop: `k + 1` bytes from the address in `a6`, counted down
in `a5`. -/
theorem head (k : Nat) : ∀ t : State, Loaded t.mem entry code → t.pc = 0x80006c78#32 →
    t.get 15#5 = BitVec.ofNat 32 (k + 1) → k + 1 < 2 ^ 32 →
    Apart entry code.size (t.get 16#5) (k + 1) →
    Leads t fun u => u = (((t.fill (t.get 16#5) (k + 1) ((t.get 11#5).extractLsb 7 0)).set 15#5
      0#32).set 16#5 (t.get 16#5 + BitVec.ofNat 32 (k + 1))).jump 0x80006c82#32 := by
  induction k with
  | zero =>
    intro t hload hpc h15 _ hct
    walk_to 0x80006c82#32
    arrive
    rw [← State.fill_store, State.fill_zero]
    rfl
  | succ k ih =>
    intro t hload hpc h15 hk hct
    mstep
    walk_to 0x80006c78#32
    refine Leads.then (ih _ (by is_loaded) (by tidy) (by tidy; bv_omega) (by omega)
      (by tidy; exact hct.of_part (by bv_omega))) ?_
    rintro u rfl
    arrive
    tidy
    rw [State.fill_store, show 1#32 + BitVec.ofNat 32 (k + 1) = BitVec.ofNat 32 (k + 1 + 1) by bv_omega]

/-- The second loop: `m + 1` words from the address in `a4` up to the
address in `a3`. -/
theorem words (b : BitVec 8) (m : Nat) : ∀ t : State, Loaded t.mem entry code →
    t.pc = 0x80006c9e#32 → t.get 15#5 = b ++ b ++ b ++ b →
    t.get 13#5 = t.get 14#5 + BitVec.ofNat 32 (4 * (m + 1)) →
    (t.get 14#5).toNat + 4 * (m + 1) < 2 ^ 32 →
    Apart entry code.size (t.get 14#5) (4 * (m + 1)) →
    Leads t fun u => u =
      ((t.fill (t.get 14#5) (4 * (m + 1)) b).set 14#5 (t.get 13#5)).jump 0x80006ca6#32 := by
  induction m with
  | zero =>
    intro t hload hpc h15 h13 hfit hct
    walk_to 0x80006ca6#32
    arrive
    tidy
    rw [← State.fill_put, State.fill_zero]
  | succ m ih =>
    intro t hload hpc h15 h13 hfit hct
    mstep
    walk_to 0x80006c9e#32
    refine Leads.then (ih _ (by is_loaded) (by tidy) (by tidy) (by tidy; bv_omega)
      (by tidy; bv_omega) (by tidy; exact hct.of_part (by bv_omega))) ?_
    rintro u rfl
    arrive
    tidy
    rw [State.fill_put, show 4 * (m + 1 + 1) = 4 * (m + 1) + 4 by omega]

/-- The last loop: `k + 1` bytes from the address in `a3`, counted down in
`a2`. -/
theorem tail (k : Nat) : ∀ t : State, Loaded t.mem entry code → t.pc = 0x80006cbc#32 →
    t.get 12#5 = BitVec.ofNat 32 (k + 1) → k + 1 < 2 ^ 32 →
    Apart entry code.size (t.get 13#5) (k + 1) →
    Leads t fun u => u = (((t.fill (t.get 13#5) (k + 1) ((t.get 11#5).extractLsb 7 0)).set 12#5
      0#32).set 13#5 (t.get 13#5 + BitVec.ofNat 32 (k + 1))).jump 0x80006cc6#32 := by
  induction k with
  | zero =>
    intro t hload hpc h12 _ hct
    walk_to 0x80006cc6#32
    arrive
    rw [← State.fill_store, State.fill_zero]
    rfl
  | succ k ih =>
    intro t hload hpc h12 hk hct
    mstep
    walk_to 0x80006cbc#32
    refine Leads.then (ih _ (by is_loaded) (by tidy) (by tidy; bv_omega) (by omega)
      (by tidy; exact hct.of_part (by bv_omega))) ?_
    rintro u rfl
    arrive
    tidy
    rw [State.fill_store, show 1#32 + BitVec.ofNat 32 (k + 1) = BitVec.ofNat 32 (k + 1 + 1) by bv_omega]

/-! ## The code around the loops -/

/-- The byte in the low end of a word, times `0x01010101`, is that byte
four times. -/
theorem spread (v : Word) : (v &&& 255#32) * 16843009#32 =
    v.extractLsb 7 0 ++ v.extractLsb 7 0 ++ v.extractLsb 7 0 ++ v.extractLsb 7 0 := by
  have h : ∀ b : BitVec 8, b.zeroExtend 32 * 16843009#32 = b ++ b ++ b ++ b := by decide +kernel
  rw [← h]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_and, BitVec.extractLsb_toNat]
  rw [Nat.mod_eq_of_lt (a := _ % 256) (by omega)]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

/-- The mask that rounds down to a multiple of four, as two shifts, which
`bv_omega` can count with. -/
theorem round (x : Word) : x &&& 4294967292#32 = x >>> 2 <<< 2 := by
  rw [BitVec.shiftLeft_ushiftRight]; rfl

/-- The mask that leaves the remainder of a division by four. -/
theorem left (x : Word) : (x &&& 3#32).toNat = x.toNat % 4 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 2

/-- From the word loop to the end: `n` bytes from the address in `a4`,
at least one word of them. -/
theorem rest (t : State) (n : Nat) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x80006c82#32)
    (hn : t.get 12#5 - t.get 13#5 = BitVec.ofNat 32 n) (hw : 4 ≤ n)
    (hfit : (t.get 14#5).toNat + n < 2 ^ 32) (hct : Apart entry code.size (t.get 14#5) n) :
    Leads t fun u => ∃ j12 j13 j14 j15 j16, u =
      ((((((t.fill (t.get 14#5) n ((t.get 11#5).extractLsb 7 0)).set 12#5 j12).set 13#5 j13).set
        14#5 j14).set 15#5 j15).set 16#5 j16).jump (t.get 1#5 &&& ~~~1#32) := by
  walk_to 0x80006c9e#32
  subst_vars
  rw [taken _ _ (by rw [round]; bv_omega)]
  walk_to 0x80006c9e#32
  subst_vars
  refine Leads.then (words ((t.get 11#5).extractLsb 7 0) (n / 4 - 1) _ (by is_loaded) (by tidy)
    (by tidy; exact spread _) (by tidy; rw [round]; bv_omega) (by tidy; omega)
    (by tidy; exact hct.of_part (by bv_omega))) ?_
  rintro u rfl
  tidy
  walk_to 0x80006cbc#32
  subst_vars
  have hl := left (BitVec.ofNat 32 n)
  by_cases hr : n % 4 = 0
  · rw [passed _ _ (by rw [round]; bv_omega)]
    walk
    arrive
    rw [show 4 * (n / 4 - 1 + 1) = n by omega]
    exact ⟨_, _, _, _, _, rfl⟩
  · rw [taken _ _ (by rw [round]; bv_omega)]
    refine Leads.then (tail (n % 4 - 1) _ (by is_loaded) (by tidy) (by tidy; bv_omega)
      (by omega) (by tidy; exact hct.of_part (by rw [round]; bv_omega))) ?_
    rintro u rfl
    tidy
    rw [show (BitVec.ofNat 32 n &&& 4294967292#32) + t.get 14#5 =
        t.get 14#5 + BitVec.ofNat 32 (4 * (n / 4 - 1 + 1)) by rw [round]; bv_omega,
      State.fill_fill _ _ _ _ _ (by omega),
      show 4 * (n / 4 - 1 + 1) + (n % 4 - 1 + 1) = n by omega]
    walk
    arrive
    exact ⟨_, _, _, _, _, rfl⟩

/-! ## The whole function -/

/-- Two registers that were not written, said as written with what they
held. -/
theorem unwritten (x : State) (p : Word) :
    x.jump p = ((x.set 15#5 (x.get 15#5)).set 16#5 (x.get 16#5)).jump p := by
  rw [State.set_same x 15#5 _ rfl, State.set_same x 16#5 _ rfl]

/-- What the bytes of `memset` do: the `n` bytes from the address in `a0`
hold the low byte of `a1`; five registers that a caller does not rely on
have changed, nothing else has; and the processor is at the return
address. -/
theorem memset_bytes (s : State) (n : Nat) (hload : Loaded s.mem entry code) (hpc : s.pc = entry)
    (hn : s.get 12#5 = BitVec.ofNat 32 n) (hfit : (s.get 10#5).toNat + n < 2 ^ 32)
    (hct : Apart entry code.size (s.get 10#5) n) :
    Leads s fun u => ∃ j12 j13 j14 j15 j16, u =
      ((((((s.fill (s.get 10#5) n ((s.get 11#5).extractLsb 7 0)).set 12#5 j12).set 13#5 j13).set
        14#5 j14).set 15#5 j15).set 16#5 j16).jump (s.get 1#5 &&& ~~~1#32) := by
  replace hpc : s.pc = 0x80006c60#32 := hpc
  by_cases hsmall : n < 16
  · by_cases hz : n = 0
    · subst hz
      walk
      arrive
      rw [State.fill_zero]
      exact ⟨s.get 12#5, _, _, _, _, by rw [State.set_same s 12#5 _ rfl]; exact unwritten _ _⟩
    · walk_to 0x80006cbc#32
      refine Leads.then (tail (n - 1) _ (by is_loaded) (by tidy) (by tidy; bv_omega) (by omega)
        (by tidy; exact hct.of_part (by bv_omega))) ?_
      rintro u rfl
      tidy
      walk
      arrive
      rw [show n - 1 + 1 = n by omega]
      exact ⟨_, _, _, _, _, unwritten _ _⟩
  · obtain ⟨h, e, h4⟩ : ∃ h, (0#32 - s.get 10#5) &&& 3#32 = BitVec.ofNat 32 h ∧ h < 4 :=
      ⟨((0#32 - s.get 10#5) &&& 3#32).toNat, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq],
        by rw [left]; omega⟩
    by_cases h0 : h = 0
    · subst h0
      walk_to 0x80006c82#32
      subst_vars
      rw [e, passed _ _ (by bv_omega)]
      refine Leads.then (rest _ n (by is_loaded) (by tidy) (by tidy; bv_omega) (by omega)
        (by tidy) (by tidy)) ?_
      rintro u ⟨j12, j13, j14, j15, j16, rfl⟩
      refine Leads.here ?_
      tidy
      exact ⟨_, _, _, _, _, rfl⟩
    · walk_to 0x80006c78#32
      subst_vars
      rw [e, taken _ _ (by bv_omega)]
      walk_to 0x80006c78#32
      refine Leads.then (head (h - 1) _ (by is_loaded) (by tidy) (by tidy; bv_omega) (by omega)
        (by tidy; exact hct.of_part (by bv_omega))) ?_
      rintro u rfl
      tidy
      rw [show h - 1 + 1 = h by omega]
      refine Leads.then (rest _ (n - h) (by is_loaded) (by tidy) (by tidy; bv_omega) (by omega)
        (by tidy; bv_omega) (by tidy; exact hct.of_part (by bv_omega))) ?_
      rintro u ⟨j12, j13, j14, j15, j16, rfl⟩
      subst_vars
      refine Leads.here ?_
      tidy
      rw [State.fill_fill _ _ _ _ _ (by omega), show h + (n - h) = n by omega]
      exact ⟨_, _, _, _, _, rfl⟩

/-- Why the theorem asks that the area ends below the top of the address
space: fewer than sixteen bytes that end exactly there are not written.
The code compares the first address with the one after the last, which
has come round to zero. -/
theorem nothing_at_the_top (s : State) (n : Nat) (hload : Loaded s.mem entry code)
    (hpc : s.pc = entry) (hn : s.get 12#5 = BitVec.ofNat 32 n) (h0 : 0 < n) (hsmall : n < 16)
    (htop : (s.get 10#5).toNat + n = 2 ^ 32) :
    Leads s fun u => u.mem = s.mem ∧ u.pc = s.get 1#5 &&& ~~~1#32 := by
  replace hpc : s.pc = 0x80006c60#32 := hpc
  walk
  arrive

end MC.Proof.KernelMemset

#print axioms MC.Proof.KernelMemset.memset_bytes
#print axioms MC.Proof.KernelMemset.nothing_at_the_top
