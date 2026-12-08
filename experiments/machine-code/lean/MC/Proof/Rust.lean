import MC.Image.Rust

/-!
# The bytes that `rustc` made of `checksum::with` meet its specification
-/

open MC MC.Image.Rust DeRTOS.Spec

namespace MC.Proof.Rust

/-- The loop body of the compiled code is the division step of the
specification, without its branch. -/
theorem shift_branchless (x : Word) :
    x >>> 1 ^^^ (x <<< 31).sshiftRight 31 &&& 2197175160#32 = shift x := by
  unfold shift polynomial
  grind

/-- The five instructions before the loop. -/
theorem head (s : State) (hload : Loaded s.mem entry code) (hpc : s.pc = 0x20010000#32) :
    ∃ s', run 5 s = some s' ∧ s'.pc = 0x20010010#32 ∧
      s'.get 12#5 = s.get 10#5 ^^^ s.get 11#5 ^^^ 4294967295#32 ∧
      s'.get 10#5 = 8#32 ∧ s'.get 11#5 = 2197175160#32 ∧ s'.mem = s.mem ∧
      ∀ q, q ≠ 10#5 → q ≠ 11#5 → q ≠ 12#5 → s'.get q = s.get q := by
  instr step_0
  instr step_2
  instr step_6
  instr step_10
  instr step_12
  intro q h10 h11 h12
  simp [*]

set_option maxRecDepth 10000 in
/-- The seven instructions of the loop: one division step, and the count
one lower. -/
theorem body (s : State) (hload : Loaded s.mem entry code) (hpc : s.pc = 0x20010010#32)
    (h11 : s.get 11#5 = 2197175160#32) :
    ∃ s', run 7 s = some s' ∧
      s'.pc = (if s.get 10#5 + 4294967295#32 = 0#32 then 0x20010020#32 else 0x20010010#32) ∧
      s'.get 12#5 = shift (s.get 12#5) ∧ s'.get 10#5 = s.get 10#5 + 4294967295#32 ∧
      s'.mem = s.mem ∧ ∀ q, q ≠ 10#5 → q ≠ 12#5 → q ≠ 13#5 → s'.get q = s.get q := by
  instr step_16
  instr step_20
  instr step_22
  instr step_24
  instr step_26
  instr step_28
  instr step_30
  by_cases h : s.get 10#5 + 4294967295#32 = 0#32 <;> simp [h, shift_branchless] <;>
    (intro q h10 h12 h13; simp [*])

/-- The two instructions after the loop. -/
theorem tail (s : State) (hload : Loaded s.mem entry code) (hpc : s.pc = 0x20010020#32) :
    ∃ s', run 2 s = some s' ∧ s'.pc = s.get 1#5 &&& ~~~1#32 ∧
      s'.get 10#5 = s.get 12#5 ^^^ 4294967295#32 ∧ s'.mem = s.mem ∧
      ∀ q, q ≠ 10#5 → s'.get q = s.get q := by
  instr step_32
  instr step_36
  intro q h10
  by_cases h0 : q = 0#5 <;> simp [*]

/-- The loop: as many division steps as the count in `a0` says. -/
theorem loop (n : Nat) (hn : n < 8) (s : State) (hload : Loaded s.mem entry code)
    (hpc : s.pc = 0x20010010#32) (h11 : s.get 11#5 = 2197175160#32)
    (h10 : s.get 10#5 = BitVec.ofNat 32 (n + 1)) :
    ∃ s', run (7 * (n + 1)) s = some s' ∧ s'.pc = 0x20010020#32 ∧
      s'.get 12#5 = shift^[n + 1] (s.get 12#5) ∧ s'.mem = s.mem ∧
      ∀ q, q ≠ 10#5 → q ≠ 12#5 → q ≠ 13#5 → s'.get q = s.get q := by
  induction n generalizing s with
  | zero =>
    obtain ⟨s', hrun, hpc', h12, -, hmem, hrest⟩ := body s hload hpc h11
    refine ⟨s', hrun, ?_, ?_, hmem, hrest⟩
    · simpa [h10] using hpc'
    · simpa using h12
  | succ n ih =>
    obtain ⟨s1, hrun, hpc1, h12, h10', hmem, hrest⟩ := body s hload hpc h11
    have hcount : s.get 10#5 + 4294967295#32 = BitVec.ofNat 32 (n + 1) := by
      rw [h10]; bv_omega
    have hmore : BitVec.ofNat 32 (n + 1) ≠ 0#32 := by bv_omega
    rw [hcount] at hpc1 h10'
    simp only [hmore, ite_false] at hpc1
    obtain ⟨s', hrun', hpc', h12', hmem', hrest'⟩ :=
      ih (by omega) s1 (hmem ▸ hload) hpc1 (by rw [hrest _ (by decide) (by decide) (by decide), h11]) h10'
    refine ⟨s', ?_, hpc', ?_, hmem'.trans hmem, ?_⟩
    · rw [show 7 * (n + 1 + 1) = 7 + 7 * (n + 1) by omega, run_add, hrun]
      exact hrun'
    · rw [h12', h12, ← Function.iterate_succ_apply]
    · intro q h10 h12 h13
      rw [hrest' q h10 h12 h13, hrest q h10 h12 h13]

/-- A register that a function keeps is none of those that this one uses. -/
theorem kept_unused : ∀ r, kept r → r ≠ 10#5 ∧ r ≠ 11#5 ∧ r ≠ 12#5 ∧ r ≠ 13#5 := by
  unfold kept
  decide

/-- Started at its first instruction with a checksum in `a0` and a byte in
`a1`, the code returns to its caller with the checksum one byte further in
`a0`. It has changed neither the memory nor a register that a function
keeps. -/
theorem checksum_with (s : State) (sum : Word) (byte : BitVec 8)
    (hload : Loaded s.mem entry code) (hpc : s.pc = entry)
    (ha0 : s.get 10#5 = sum) (ha1 : s.get 11#5 = byte.setWidth 32) :
    ∃ s', run 63 s = some s' ∧ s'.pc = s.get 1#5 &&& ~~~1#32 ∧ s'.get 10#5 = sumWith sum byte ∧
      s'.mem = s.mem ∧ ∀ r, kept r → s'.get r = s.get r := by
  obtain ⟨s1, hrun1, hpc1, h12, h10, h11, hmem1, hrest1⟩ := head s hload hpc
  obtain ⟨s2, hrun2, hpc2, h12', hmem2, hrest2⟩ :=
    loop 7 (by omega) s1 (hmem1 ▸ hload) hpc1 h11 h10
  obtain ⟨s3, hrun3, hpc3, h10', hmem3, hrest3⟩ := tail s2 (hmem2 ▸ hmem1 ▸ hload) hpc2
  refine ⟨s3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 63 = 5 + (7 * (7 + 1) + 2) by rfl, run_add, hrun1, Option.bind_some, run_add, hrun2]
    exact hrun3
  · rw [hpc3, hrest2 _ (by decide) (by decide) (by decide),
      hrest1 _ (by decide) (by decide) (by decide)]
  · rw [h10', h12', h12, ha0, ha1]
    have : BitVec.allOnes 32 = 4294967295#32 := by decide
    simp only [sumWith, this]
    ac_rfl
  · rw [hmem3, hmem2, hmem1]
  · intro r hr
    obtain ⟨h10, h11, h12, h13⟩ := kept_unused r hr
    rw [hrest3 r h10, hrest2 r h10 h12 h13, hrest1 r h10 h11 h12]

end MC.Proof.Rust

#print axioms MC.Proof.Rust.checksum_with
