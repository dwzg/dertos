import MC.Image.GccCpp

/-!
# The bytes that `g++` made of the C++ version meet the same specification
-/

open MC MC.Image.GccCpp DeRTOS.Spec

namespace MC.Proof.GccCpp

theorem shift_branchless (x : Word) :
    x >>> 1 ^^^ (x <<< 31).sshiftRight 31 &&& 2197175160#32 = shift x := by
  unfold shift polynomial
  grind

theorem head (s : State) (hload : Loaded s.mem entry code) (hpc : s.pc = 0x20010000#32) :
    ∃ s', run 5 s = some s' ∧ s'.pc = 0x20010010#32 ∧
      s'.get 10#5 = s.get 10#5 ^^^ s.get 11#5 ^^^ 4294967295#32 ∧
      s'.get 15#5 = 8#32 ∧ s'.get 13#5 = 2197175160#32 ∧ s'.mem = s.mem ∧
      ∀ q, q ≠ 10#5 → q ≠ 13#5 → q ≠ 15#5 → s'.get q = s.get q := by
  instr step_0
  instr step_2
  instr step_6
  instr step_10
  instr step_12
  arrive
  intro q h10 h13 h15
  simp [*]

theorem body (s : State) (hload : Loaded s.mem entry code) (hpc : s.pc = 0x20010010#32)
    (h13 : s.get 13#5 = 2197175160#32) :
    ∃ s', run 7 s = some s' ∧
      s'.pc = (if s.get 15#5 + 4294967295#32 = 0#32 then 0x20010022#32 else 0x20010010#32) ∧
      s'.get 10#5 = shift (s.get 10#5) ∧ s'.get 15#5 = s.get 15#5 + 4294967295#32 ∧
      s'.mem = s.mem ∧
      ∀ q, q ≠ 10#5 → q ≠ 12#5 → q ≠ 14#5 → q ≠ 15#5 → s'.get q = s.get q := by
  instr step_16
  instr step_20
  instr step_24
  instr step_26
  instr step_28
  instr step_30
  instr step_32
  arrive
  by_cases h : s.get 15#5 + 4294967295#32 = 0#32 <;> simp [h, shift_branchless] <;>
    (intro q h10 h12 h14 h15; simp [*])

theorem tail (s : State) (hload : Loaded s.mem entry code) (hpc : s.pc = 0x20010022#32) :
    ∃ s', run 2 s = some s' ∧ s'.pc = s.get 1#5 &&& ~~~1#32 ∧
      s'.get 10#5 = s.get 10#5 ^^^ 4294967295#32 ∧ s'.mem = s.mem ∧
      ∀ q, q ≠ 10#5 → s'.get q = s.get q := by
  instr step_34
  instr step_38
  arrive
  intro q h10
  by_cases h0 : q = 0#5 <;> simp [*]

theorem loop (n : Nat) (hn : n < 8) (s : State) (hload : Loaded s.mem entry code)
    (hpc : s.pc = 0x20010010#32) (h13 : s.get 13#5 = 2197175160#32)
    (h15 : s.get 15#5 = BitVec.ofNat 32 (n + 1)) :
    ∃ s', run (7 * (n + 1)) s = some s' ∧ s'.pc = 0x20010022#32 ∧
      s'.get 10#5 = shift^[n + 1] (s.get 10#5) ∧ s'.mem = s.mem ∧
      ∀ q, q ≠ 10#5 → q ≠ 12#5 → q ≠ 14#5 → q ≠ 15#5 → s'.get q = s.get q := by
  induction n generalizing s with
  | zero =>
    obtain ⟨s', hrun, hpc', h10, -, hmem, hrest⟩ := body s hload hpc h13
    refine ⟨s', hrun, ?_, ?_, hmem, hrest⟩
    · simpa [h15] using hpc'
    · simpa using h10
  | succ n ih =>
    obtain ⟨s1, hrun, hpc1, h10, h15', hmem, hrest⟩ := body s hload hpc h13
    have hcount : s.get 15#5 + 4294967295#32 = BitVec.ofNat 32 (n + 1) := by
      rw [h15]; bv_omega
    have hmore : BitVec.ofNat 32 (n + 1) ≠ 0#32 := by bv_omega
    rw [hcount] at hpc1 h15'
    simp only [hmore, ite_false] at hpc1
    obtain ⟨s', hrun', hpc', h10', hmem', hrest'⟩ :=
      ih (by omega) s1 (hmem ▸ hload) hpc1
        (by rw [hrest _ (by decide) (by decide) (by decide) (by decide), h13]) h15'
    refine ⟨s', ?_, hpc', ?_, hmem'.trans hmem, ?_⟩
    · rw [show 7 * (n + 1 + 1) = 7 + 7 * (n + 1) by omega, run_add, hrun]
      exact hrun'
    · rw [h10', h10, ← Function.iterate_succ_apply]
    · intro q h10 h12 h14 h15
      rw [hrest' q h10 h12 h14 h15, hrest q h10 h12 h14 h15]

theorem kept_unused : ∀ r, kept r →
    r ≠ 10#5 ∧ r ≠ 12#5 ∧ r ≠ 13#5 ∧ r ≠ 14#5 ∧ r ≠ 15#5 := by
  unfold kept
  decide

/-- The same statement as for the Rust image, about other bytes. -/
theorem checksum_with (s : State) (sum : Word) (byte : BitVec 8)
    (hload : Loaded s.mem entry code) (hpc : s.pc = entry)
    (ha0 : s.get 10#5 = sum) (ha1 : s.get 11#5 = byte.setWidth 32) :
    ∃ s', run 63 s = some s' ∧ s'.pc = s.get 1#5 &&& ~~~1#32 ∧ s'.get 10#5 = sumWith sum byte ∧
      s'.mem = s.mem ∧ ∀ r, kept r → s'.get r = s.get r := by
  obtain ⟨s1, hrun1, hpc1, h10, h15, h13, hmem1, hrest1⟩ := head s hload hpc
  obtain ⟨s2, hrun2, hpc2, h10', hmem2, hrest2⟩ :=
    loop 7 (by omega) s1 (hmem1 ▸ hload) hpc1 h13 h15
  obtain ⟨s3, hrun3, hpc3, h10'', hmem3, hrest3⟩ := tail s2 (hmem2 ▸ hmem1 ▸ hload) hpc2
  refine ⟨s3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 63 = 5 + (7 * (7 + 1) + 2) by rfl, run_add, hrun1, Option.bind_some, run_add, hrun2]
    exact hrun3
  · rw [hpc3, hrest2 _ (by decide) (by decide) (by decide) (by decide),
      hrest1 _ (by decide) (by decide) (by decide)]
  · rw [h10'', h10', h10, ha0, ha1]
    have : BitVec.allOnes 32 = 4294967295#32 := by decide
    simp only [sumWith, this]
    ac_rfl
  · rw [hmem3, hmem2, hmem1]
  · intro r hr
    obtain ⟨h10, h12, h13, h14, h15⟩ := kept_unused r hr
    rw [hrest3 r h10, hrest2 r h10 h12 h14 h15, hrest1 r h10 h13 h15]

end MC.Proof.GccCpp

#print axioms MC.Proof.GccCpp.checksum_with
