import MC.Image.GccC
import Mathlib.Tactic.IntervalCases

/-!
# The bytes that `gcc` made of the C version meet the same specification

`gcc` saw that the loop is a checksum and replaced it: it turns the word
around bit by bit, takes one step of a byte with a table of 256 words, and
turns the result around again.
-/

open MC MC.Image.GccC DeRTOS.Spec

namespace MC.Proof.GccC

/-- The division step from the other end: the most significant bit first. -/
def shiftL (v : Word) : Word := if v.msb then v <<< 1 ^^^ 0x1EDC6F41#32 else v <<< 1

/-- Neighbouring groups of `k` bits change places. -/
def swap (k : Nat) (low high : Word) (v : Word) : Word := (v &&& high) >>> k ||| (v &&& low) <<< k

/-- A word turned around, as the code does it. -/
def turn (v : Word) : Word :=
  swap 1 0x55555555#32 0xAAAAAAAA#32 (swap 2 0x33333333#32 0xCCCCCCCC#32
    (swap 4 0x0F0F0F0F#32 0xF0F0F0F0#32 (swap 8 0x00FF00FF#32 0xFF00FF00#32 (v <<< 16 ||| v >>> 16))))

/-! ## What the code computes, against the specification -/

/-- `turn` turns a word around: the bit at `i` was the bit at `31 - i`. -/
theorem turn_bit (v : Word) (i : Nat) (h : i < 32) : (turn v)[i] = v[31 - i] := by
  unfold turn swap
  interval_cases i <;> simp

/-- Turned around twice, a word is as it was. -/
theorem turn_turn (v : Word) : turn (turn v) = v := by
  ext i hi
  rw [turn_bit, turn_bit]
  congr 1
  omega

theorem turn_xor (a b : Word) : turn (a ^^^ b) = turn a ^^^ turn b := by
  ext i hi
  simp [turn_bit]

theorem turn_moved (v : Word) : turn v <<< 1 = turn (v >>> 1) := by
  ext i hi
  interval_cases i <;> simp [turn_bit]

/-- The constant of the code is the polynomial of the specification, turned
around. -/
theorem turn_polynomial : turn polynomial = 0x1EDC6F41#32 := by decide

/-- The test of the lowest bit, as the specification writes it. -/
theorem low_bit (v : Word) : (v &&& 1#32 = 1#32) = (v.getLsbD 0 = true) := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases v.getLsbD 0 <;> simp

/-- A step from the other end of a word turned around is a step of the
specification, turned around. -/
theorem shiftL_turn (v : Word) : shiftL (turn v) = turn (shift v) := by
  have hm : (turn v).msb = v.getLsbD 0 := by
    simp [BitVec.msb_eq_getLsbD_last, turn_bit]
  unfold shiftL shift
  simp only [hm, low_bit]
  cases v.getLsbD 0 <;> simp only [reduceIte, Bool.false_eq_true]
  · exact turn_moved v
  · rw [turn_xor, turn_polynomial, turn_moved]

/-- So any number of steps can be taken on the word turned around. -/
theorem turn_iterate (n : Nat) (v : Word) : turn (shiftL^[n] (turn v)) = shift^[n] v := by
  induction n with
  | zero => exact turn_turn v
  | succ n ih =>
    have h : shiftL^[n] (turn v) = turn (shift^[n] v) := by rw [← ih, turn_turn]
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, shiftL_turn, turn_turn]

/-- The step from the other end goes through an exclusive or. -/
theorem shiftL_xor (a b : Word) : shiftL (a ^^^ b) = shiftL a ^^^ shiftL b := by
  unfold shiftL
  grind

theorem iterate_xor (n : Nat) (a b : Word) :
    shiftL^[n] (a ^^^ b) = shiftL^[n] a ^^^ shiftL^[n] b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, shiftL_xor, ih]

/-- Up to eight steps of a word whose first byte is zero only move it. -/
theorem low_steps (y : Word) (n : Nat) (h : n ≤ 8) :
    shiftL^[n] (y &&& 0x00FFFFFF#32) = (y &&& 0x00FFFFFF#32) <<< n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm : ((y &&& 0x00FFFFFF#32) <<< n).msb = false := by
      have : n < 8 := by omega
      interval_cases n <;> simp [BitVec.msb_eq_getLsbD_last]
    rw [Function.iterate_succ_apply', ih (by omega), shiftL, hm]
    simp [BitVec.shiftLeft_add]

/-- A word is its first byte and the rest. -/
theorem parts (y : Word) : y = (y &&& 0x00FFFFFF#32) ^^^ (y >>> 24) <<< 24 := by
  ext i hi
  interval_cases i <;> simp

theorem low_moved (y : Word) : (y &&& 0x00FFFFFF#32) <<< 8 = y <<< 8 := by
  ext i hi
  interval_cases i <;> simp

/-- Eight steps at once: the word moves on by a byte, and the byte that
leaves it decides what is added. -/
theorem byte_step (y : Word) : shiftL^[8] y = y <<< 8 ^^^ shiftL^[8] ((y >>> 24) <<< 24) := by
  conv_lhs => rw [parts y]
  rw [iterate_xor, low_steps y 8 (by omega), low_moved]

/-- Every word of the table is eight steps of its index as the first byte. -/
theorem table_word : ∀ i : Fin 256,
    table[4 * i.val + 3]! ++ table[4 * i.val + 2]! ++ table[4 * i.val + 1]! ++ table[4 * i.val]! =
      shiftL^[8] (BitVec.ofNat 32 i.val <<< 24) := by decide +kernel

/-- What the code reads from the table. -/
theorem lookup (s : State) (htable : Loaded s.mem tableAt table) (y : Word) :
    s.word (y >>> 24 <<< 2 + tableAt) = shiftL^[8] (y >>> 24 <<< 24) := by
  have hn : (y >>> 24).toNat < 256 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  generalize y >>> 24 = index at hn ⊢
  have byte : ∀ k, k < 4 →
      s.mem (index <<< 2 + tableAt + BitVec.ofNat 32 k) = table[4 * index.toNat + k]! := by
    intro k hk
    have hin : 4 * index.toNat + k < table.size := by
      have : table.size = 1024 := by decide +kernel
      omega
    have ha : index <<< 2 + tableAt + BitVec.ofNat 32 k =
        tableAt + BitVec.ofNat 32 (4 * index.toNat + k) := by
      rw [BitVec.shiftLeft_eq_mul_twoPow]
      unfold tableAt
      bv_omega
    rw [ha, htable _ hin, getElem!_pos]
  have h3 : s.mem (index <<< 2 + tableAt + 3) = table[4 * index.toNat + 3]! := byte 3 (by omega)
  have h2 : s.mem (index <<< 2 + tableAt + 2) = table[4 * index.toNat + 2]! := byte 2 (by omega)
  have h1 : s.mem (index <<< 2 + tableAt + 1) = table[4 * index.toNat + 1]! := byte 1 (by omega)
  have h0 : s.mem (index <<< 2 + tableAt) = table[4 * index.toNat]! := by
    simpa using byte 0 (by omega)
  rw [State.word, h3, h2, h1, h0, table_word ⟨index.toNat, hn⟩, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

/-! ## The code, block by block -/

/-- The registers that the code writes. -/
def used (q : Reg) : Prop :=
  q = 6#5 ∨ q = 10#5 ∨ q = 11#5 ∨ q = 12#5 ∨ q = 13#5 ∨ q = 14#5 ∨ q = 15#5 ∨ q = 16#5 ∨
    q = 17#5 ∨ q = 28#5 ∨ q = 29#5

/-- Up to the table: the word is turned around, and eight registers hold
the masks for doing it again. -/
theorem first (s : State) (hload : Loaded s.mem entry code) (hpc : s.pc = 0x20010000#32) :
    ∃ s', run 41 s = some s' ∧ s'.pc = 0x20010086#32 ∧
      s'.get 10#5 = turn (s.get 11#5 ^^^ s.get 10#5 ^^^ 4294967295#32) ∧
      s'.get 12#5 = 0x00FF00FF#32 ∧ s'.get 28#5 = 0xFF00FF00#32 ∧
      s'.get 13#5 = 0x0F0F0F0F#32 ∧ s'.get 6#5 = 0xF0F0F0F0#32 ∧
      s'.get 14#5 = 0x33333333#32 ∧ s'.get 17#5 = 0xCCCCCCCC#32 ∧
      s'.get 15#5 = 0x55555555#32 ∧ s'.get 16#5 = 0xAAAAAAAA#32 ∧ s'.mem = s.mem ∧
      ∀ q, ¬used q → s'.get q = s.get q := by
  instr step_0
  instr step_2
  instr step_6
  instr step_10
  instr step_14
  instr step_16
  instr step_20
  instr step_22
  instr step_26
  instr step_30
  instr step_34
  instr step_38
  instr step_40
  instr step_42
  instr step_46
  instr step_50
  instr step_54
  instr step_56
  instr step_60
  instr step_64
  instr step_68
  instr step_70
  instr step_72
  instr step_76
  instr step_80
  instr step_84
  instr step_86
  instr step_90
  instr step_94
  instr step_98
  instr step_100
  instr step_102
  instr step_104
  instr step_108
  instr step_112
  instr step_116
  instr step_120
  instr step_124
  instr step_128
  instr step_130
  instr step_132
  arrive
  refine ⟨rfl, fun q hq => ?_⟩
  simp only [used, not_or] at hq
  simp only [hq, reduceIte]

/-- The table: the word moves on by a byte, and the byte that leaves it
chooses a word of the table. -/
theorem second (s : State) (hload : Loaded s.mem entry code) (hpc : s.pc = 0x20010086#32) :
    ∃ s', run 8 s = some s' ∧ s'.pc = 0x2001009c#32 ∧
      s'.get 10#5 = s.get 10#5 <<< 8 ^^^ s.word ((s.get 10#5 >>> 24) <<< 2 + tableAt) ∧
      s'.mem = s.mem ∧ ∀ q, q ≠ 10#5 → q ≠ 11#5 → q ≠ 29#5 → s'.get q = s.get q := by
  instr step_134
  instr step_138
  instr step_142
  instr step_146
  instr step_148
  instr step_150
  instr step_152
  instr step_154
  arrive
  refine ⟨rfl, fun q h10 h11 h29 => ?_⟩
  simp only [h10, h11, h29, reduceIte]

/-- After the table: the word is turned around again. -/
theorem third (s : State) (hload : Loaded s.mem entry code) (hpc : s.pc = 0x2001009c#32)
    (h12 : s.get 12#5 = 0x00FF00FF#32) (h28 : s.get 28#5 = 0xFF00FF00#32)
    (h13 : s.get 13#5 = 0x0F0F0F0F#32) (h6 : s.get 6#5 = 0xF0F0F0F0#32)
    (h14 : s.get 14#5 = 0x33333333#32) (h17 : s.get 17#5 = 0xCCCCCCCC#32)
    (h15 : s.get 15#5 = 0x55555555#32) (h16 : s.get 16#5 = 0xAAAAAAAA#32) :
    ∃ s', run 23 s = some s' ∧ s'.pc = 0x200100d4#32 ∧ s'.get 10#5 = turn (s.get 10#5) ∧
      s'.mem = s.mem ∧ ∀ q, ¬used q → s'.get q = s.get q := by
  instr step_156
  instr step_160
  instr step_162
  instr step_164
  instr step_166
  instr step_170
  instr step_172
  instr step_174
  instr step_176
  instr step_178
  instr step_182
  instr step_184
  instr step_186
  instr step_188
  instr step_190
  instr step_194
  instr step_196
  instr step_198
  instr step_200
  instr step_202
  instr step_206
  instr step_208
  instr step_210
  arrive
  refine ⟨?_, fun q hq => ?_⟩
  · simp only [turn, swap, BitVec.and_comm 16711935#32, BitVec.and_comm 252645135#32,
      BitVec.and_comm 858993459#32, BitVec.and_comm 1431655765#32,
      BitVec.or_comm (s.get 10#5 >>> 16)]
  · simp only [used, not_or] at hq
    simp only [hq, reduceIte]

/-- The end: the result is inverted, and the code returns. -/
theorem last (s : State) (hload : Loaded s.mem entry code) (hpc : s.pc = 0x200100d4#32) :
    ∃ s', run 2 s = some s' ∧ s'.pc = s.get 1#5 &&& ~~~1#32 ∧
      s'.get 10#5 = s.get 10#5 ^^^ 4294967295#32 ∧ s'.mem = s.mem ∧
      ∀ q, q ≠ 10#5 → s'.get q = s.get q := by
  instr step_212
  instr step_216
  arrive
  intro q h10
  by_cases h0 : q = 0#5 <;> simp [*]

/-- A register that a function keeps, and the one with the address to
return to, are none of those that this code writes. -/
theorem kept_unused : ∀ r, kept r ∨ r = 1#5 → ¬used r := by
  unfold kept used
  decide

/-- Started at its first instruction with a checksum in `a0` and a byte in
`a1`, the code returns to its caller with the checksum one byte further in
`a0`. It has changed neither the memory nor a register that a function
keeps. The table has to be in memory with the code: both are the image. -/
theorem checksum_with (s : State) (sum : Word) (byte : BitVec 8)
    (hload : Loaded s.mem entry code) (htable : Loaded s.mem tableAt table) (hpc : s.pc = entry)
    (ha0 : s.get 10#5 = sum) (ha1 : s.get 11#5 = byte.setWidth 32) :
    ∃ s', run 74 s = some s' ∧ s'.pc = s.get 1#5 &&& ~~~1#32 ∧ s'.get 10#5 = sumWith sum byte ∧
      s'.mem = s.mem ∧ ∀ r, kept r → s'.get r = s.get r := by
  obtain ⟨s1, hrun1, hpc1, turned, h12, h28, h13, h6, h14, h17, h15, h16, hmem1, hrest1⟩ :=
    first s hload hpc
  obtain ⟨s2, hrun2, hpc2, stepped, hmem2, hrest2⟩ := second s1 (hmem1 ▸ hload) hpc1
  have mask : ∀ q v, s1.get q = v → q ≠ 10#5 → q ≠ 11#5 → q ≠ 29#5 → s2.get q = v :=
    fun q v h a b c => (hrest2 q a b c).trans h
  obtain ⟨s3, hrun3, hpc3, back, hmem3, hrest3⟩ :=
    third s2 (hmem2 ▸ hmem1 ▸ hload) hpc2
      (mask _ _ h12 (by decide) (by decide) (by decide))
      (mask _ _ h28 (by decide) (by decide) (by decide))
      (mask _ _ h13 (by decide) (by decide) (by decide))
      (mask _ _ h6 (by decide) (by decide) (by decide))
      (mask _ _ h14 (by decide) (by decide) (by decide))
      (mask _ _ h17 (by decide) (by decide) (by decide))
      (mask _ _ h15 (by decide) (by decide) (by decide))
      (mask _ _ h16 (by decide) (by decide) (by decide))
  obtain ⟨s4, hrun4, hpc4, inverted, hmem4, hrest4⟩ :=
    last s3 (hmem3 ▸ hmem2 ▸ hmem1 ▸ hload) hpc3
  have rest : ∀ r, kept r ∨ r = 1#5 → s3.get r = s.get r := by
    intro r hr
    have hu := kept_unused r hr
    have hn : r ≠ 10#5 ∧ r ≠ 11#5 ∧ r ≠ 29#5 := by
      simp only [used, not_or] at hu
      exact ⟨hu.2.1, hu.2.2.1, hu.2.2.2.2.2.2.2.2.2.2⟩
    rw [hrest3 r hu, hrest2 r hn.1 hn.2.1 hn.2.2, hrest1 r hu]
  refine ⟨s4, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 74 = 41 + (8 + (23 + 2)) by rfl, run_add, hrun1, Option.bind_some, run_add, hrun2,
      Option.bind_some, run_add, hrun3]
    exact hrun4
  · rw [hpc4, rest 1#5 (Or.inr rfl)]
  · rw [inverted, back, stepped, lookup s1 (hmem1 ▸ htable), ← byte_step, turned, turn_iterate,
      ha0, ha1]
    have : BitVec.allOnes 32 = 4294967295#32 := by decide
    simp only [sumWith, this]
    ac_rfl
  · rw [hmem4, hmem3, hmem2, hmem1]
  · intro r hr
    have h10 : r ≠ 10#5 := by
      have hu := kept_unused r (Or.inl hr)
      simp only [used, not_or] at hu
      exact hu.2.1
    rw [hrest4 r h10, rest r (Or.inl hr)]

end MC.Proof.GccC

#print axioms MC.Proof.GccC.checksum_with
