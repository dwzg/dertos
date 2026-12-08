import MC.Image.Kernel

/-!
# The bytes of `images_intact` in a kernel image

The function of the kernel that says whether every code region of a system
holds an intact image (ADR 0022), as the compiler left it in the kernel of
the system `check` for RISC-V: 93 instructions, with `checksum::with` of
the proven core inlined. The theorem is `images_intact`, at the end.

In order: what the code computes; the blocks of the code, 19 without a
loop inside and the loops over bits and bytes by induction; what is
carried from block to block; one region; all regions; the function.
-/

open MC MC.Image.Kernel DeRTOS.Spec

namespace MC.Proof.Kernel

/-! ## What the code computes -/

/-- The loop body of the compiled code is the division step of the
specification, without its branch. -/
theorem shift_branchless (x : Word) :
    x >>> 1 ^^^ (x <<< 31).sshiftRight 31 &&& 2197175160#32 = shift x := by
  unfold shift polynomial
  grind

/-- The division with one more byte taken in. The code keeps the rest of
the division from byte to byte; the checksum is that rest inverted, and
`sumWith` inverts twice for every byte. -/
def feed (rest : Word) (byte : BitVec 8) : Word := shift^[8] (rest ^^^ byte.zeroExtend 32)

theorem inverted_twice (x : Word) : x ^^^ 4294967295#32 ^^^ 4294967295#32 = x := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem feed_inverted (sum : Word) (byte : BitVec 8) :
    feed (sum ^^^ 4294967295#32) byte ^^^ 4294967295#32 = sumWith sum byte := by
  have : BitVec.allOnes 32 = 4294967295#32 := by decide
  simp only [feed, sumWith, this]

theorem fold_inverted (bytes : List (BitVec 8)) (sum : Word) :
    bytes.foldl feed (sum ^^^ 4294967295#32) ^^^ 4294967295#32 = bytes.foldl sumWith sum := by
  induction bytes generalizing sum with
  | nil => exact inverted_twice sum
  | cons b bs ih =>
    simp only [List.foldl_cons]
    rw [← ih (sumWith sum b), ← feed_inverted, inverted_twice]

/-- The `n` bytes of memory from `a` on. -/
def bytesAt (m : Word → BitVec 8) (a : Word) (n : Nat) : List (BitVec 8) :=
  (List.range n).map fun j => m (a + BitVec.ofNat 32 j)

/-! ## The blocks of the code, each from a state `t` that is described by
what the block needs -/

/-- No regions: the answer is yes, and nothing else is touched. -/
theorem no_regions (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x80004172#32)
    (h11 : t.get 11#5 = 0#32) :
    ∃ t', run 3 t = some t' ∧ t'.pc = t.get 1#5 &&& ~~~1#32 ∧ t'.get 10#5 = 1#32 ∧
      (∀ q, q ≠ 10#5 → t'.get q = t.get q) ∧ t'.mem = t.mem := by
  minstr step_0
  minstr step_234
  minstr step_236
  arrive
  intro q h10
  by_cases h0 : q = 0#5 <;> simp [*]

/-- Some regions: a frame of 32 bytes, two registers saved in it, and the
constants that the loops use. -/
theorem enter (t : State) (hload : Loaded t.mem entry code)
    (hcode : Clear (t.get 2#5 + 4294967264#32) entry code.size) (hpc : t.pc = 0x80004172#32)
    (h11 : ¬t.get 11#5 = 0#32) :
    ∃ t', run 15 t = some t' ∧ t'.pc = 0x8000419a#32 ∧
      t'.get 2#5 = t.get 2#5 + 4294967264#32 ∧ t'.get 9#5 = t.get 2#5 + 4294967284#32 ∧
      t'.get 6#5 = 2#32 ∧ t'.get 16#5 = 8#32 ∧ t'.get 17#5 = 1#32 ∧ t'.get 5#5 = 3#32 ∧
      t'.get 15#5 = 2197175160#32 ∧
      t'.get 7#5 = t.get 10#5 + (t.get 11#5 <<< 2 + t.get 11#5 <<< 4) ∧
      t'.word (t.get 2#5 + 4294967292#32) = t.get 8#5 ∧
      t'.word (t.get 2#5 + 4294967288#32) = t.get 9#5 ∧
      (∀ q, q ≠ 2#5 → q ≠ 5#5 → q ≠ 6#5 → q ≠ 7#5 → q ≠ 9#5 → q ≠ 12#5 → q ≠ 13#5 → q ≠ 15#5 →
        q ≠ 16#5 → q ≠ 17#5 → t'.get q = t.get q) ∧
      ∀ x, 32 ≤ (x - (t.get 2#5 + 4294967264#32)).toNat → t'.mem x = t.mem x := by
  minstr step_0
  minstr step_2
  minstr step_4
  minstr step_6
  minstr step_8
  minstr step_12
  minstr step_16
  minstr step_18
  minstr step_20
  minstr step_22
  minstr step_26
  minstr step_28
  minstr step_30
  minstr step_34
  minstr step_36
  arrive
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp (disch := decide_closed) only [State.put_word_off, State.put_word_same]
  · simp only [State.put_word_same]
  · intro q h2 h5 h6 h7 h9 h12 h13 h15 h16 h17
    simp [*]
  · intro x hx
    rw [State.put_mem_ne _ _ (by bv_omega), State.put_mem_ne _ _ (by bv_omega)]

/-- A region that is not code. -/
theorem skip (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x8000419a#32)
    (h6 : t.get 6#5 = 2#32) (haccess : ¬BitVec.zeroExtend 32 (t.mem (t.get 10#5 + 17#32)) = 2#32) :
    ∃ t', run 2 t = some t' ∧ t'.pc = 0x80004252#32 ∧
      (∀ q, q ≠ 12#5 → t'.get q = t.get q) ∧ t'.mem = t.mem := by
  minstr step_40
  minstr step_44
  arrive
  intro q h12
  simp [*]

/-- A region of code that has no room for a trailer. -/
theorem small (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x8000419a#32)
    (h6 : t.get 6#5 = 2#32) (h16 : t.get 16#5 = 8#32)
    (haccess : BitVec.zeroExtend 32 (t.mem (t.get 10#5 + 17#32)) = 2#32)
    (hsize : t.word (t.get 10#5 + 12#32) < 8#32) :
    ∃ t', run 4 t = some t' ∧ t'.pc = 0x80004260#32 ∧
      (∀ q, q ≠ 12#5 → q ≠ 28#5 → t'.get q = t.get q) ∧ t'.mem = t.mem := by
  minstr step_40
  minstr step_44
  minstr step_48
  minstr step_52
  arrive
  intro q h12 h28
  simp [*]

/-- A region of code with room for a trailer: its size. -/
theorem sized (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x8000419a#32)
    (h6 : t.get 6#5 = 2#32) (h16 : t.get 16#5 = 8#32)
    (haccess : BitVec.zeroExtend 32 (t.mem (t.get 10#5 + 17#32)) = 2#32)
    (hsize : ¬t.word (t.get 10#5 + 12#32) < 8#32) :
    ∃ t', run 4 t = some t' ∧ t'.pc = 0x800041aa#32 ∧
      t'.get 28#5 = t.word (t.get 10#5 + 12#32) ∧
      (∀ q, q ≠ 12#5 → q ≠ 28#5 → t'.get q = t.get q) ∧ t'.mem = t.mem := by
  minstr step_40
  minstr step_44
  minstr step_48
  minstr step_52
  arrive
  intro q h12 h28
  simp [*]

set_option maxHeartbeats 4000000 in
/-- The first word of the trailer, the length of the image, read a byte at
a time into the stack. -/
theorem word1 (t : State) (base size : Word) (hload : Loaded t.mem entry code)
    (hcode : Clear (t.get 2#5) entry code.size) (hpc : t.pc = 0x800041aa#32)
    (h6 : t.get 6#5 = 2#32) (h17 : t.get 17#5 = 1#32) (h5 : t.get 5#5 = 3#32)
    (h9 : t.get 9#5 = t.get 2#5 + 20#32)
    (hbase : t.word (t.get 10#5 + 8#32) = base) (hsize : t.get 28#5 = size)
    (hclear : Clear (t.get 2#5) (base + (size + 4294967288#32)) 4) :
    ∃ t', run 41 t = some t' ∧ t'.pc = 0x800041da#32 ∧
      t'.get 31#5 = base ∧ t'.get 29#5 = size + 4294967288#32 ∧
      t'.word (t.get 2#5 + 20#32) = t.word (base + (size + 4294967288#32)) ∧
      (∀ q, q ≠ 8#5 → q ≠ 11#5 → q ≠ 12#5 → q ≠ 13#5 → q ≠ 14#5 → q ≠ 29#5 → q ≠ 31#5 →
        t'.get q = t.get q) ∧
      ∀ x, 20 ≤ (x - (t.get 2#5 + 4#32)).toNat → t'.mem x = t.mem x := by
  have c0 := hclear.out 0 (by decide)
  have c1 := hclear.out 1 (by decide)
  have c2 := hclear.out 2 (by decide)
  have c3 := hclear.out 3 (by decide)
  minstr step_56
  minstr step_60
  minstr step_64
  minstr step_66
  minstr step_68
  minstr step_70
  minstr step_72
  minstr step_76
  minstr step_78
  minstr step_80
  minstr step_82
  minstr step_84
  minstr step_88
  minstr step_92
  minstr step_96
  minstr step_98
  minstr step_100
  minstr step_80
  minstr step_82
  minstr step_84
  minstr step_88
  minstr step_92
  minstr step_96
  minstr step_98
  minstr step_100
  minstr step_80
  minstr step_82
  minstr step_84
  minstr step_88
  minstr step_92
  minstr step_96
  minstr step_98
  minstr step_100
  minstr step_80
  minstr step_82
  minstr step_84
  minstr step_88
  minstr step_92
  minstr step_96
  minstr step_98
  minstr step_100
  arrive
  refine ⟨?_, ?_, ?_⟩
  · rw [State.word]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    simp (disch := decide_closed) only [State.store_mem_same, State.store_mem_off, State.low_byte]
    exact State.word_eq t _ (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega)
  · intro q h8 h11 h12 h13 h14 h29 h31
    simp [*]
  · intro x hx
    rw [State.store_mem_ne _ _ (by bv_omega), State.store_mem_ne _ _ (by bv_omega),
      State.store_mem_ne _ _ (by bv_omega), State.store_mem_ne _ _ (by bv_omega),
      State.put_mem_ne _ _ (by bv_omega), State.put_mem_ne _ _ (by bv_omega),
      State.put_mem_ne _ _ (by bv_omega), State.put_mem_ne _ _ (by bv_omega)]

set_option maxHeartbeats 4000000 in
/-- The second word of the trailer, the checksum, the same way. The first
is taken from the stack before. -/
theorem word2 (t : State) (base size : Word) (hload : Loaded t.mem entry code)
    (hcode : Clear (t.get 2#5) entry code.size) (hpc : t.pc = 0x800041da#32)
    (h6 : t.get 6#5 = 2#32) (h17 : t.get 17#5 = 1#32) (h5 : t.get 5#5 = 3#32)
    (h9 : t.get 9#5 = t.get 2#5 + 20#32)
    (hbase : t.get 31#5 = base) (hsize : t.get 28#5 = size)
    (hclear : Clear (t.get 2#5) (base + (size + 4294967292#32)) 4) :
    ∃ t', run 41 t = some t' ∧ t'.pc = 0x80004206#32 ∧
      t'.get 30#5 = t.word (t.get 2#5 + 20#32) ∧
      t'.word (t.get 2#5 + 20#32) = t.word (base + (size + 4294967292#32)) ∧
      (∀ q, q ≠ 8#5 → q ≠ 11#5 → q ≠ 12#5 → q ≠ 13#5 → q ≠ 14#5 → q ≠ 30#5 → t'.get q = t.get q) ∧
      ∀ x, 20 ≤ (x - (t.get 2#5 + 4#32)).toNat → t'.mem x = t.mem x := by
  have c0 := hclear.out 0 (by decide)
  have c1 := hclear.out 1 (by decide)
  have c2 := hclear.out 2 (by decide)
  have c3 := hclear.out 3 (by decide)
  minstr step_104
  minstr step_106
  minstr step_110
  minstr step_112
  minstr step_114
  minstr step_116
  minstr step_118
  minstr step_120
  minstr step_122
  minstr step_124
  minstr step_126
  minstr step_128
  minstr step_132
  minstr step_136
  minstr step_140
  minstr step_142
  minstr step_144
  minstr step_124
  minstr step_126
  minstr step_128
  minstr step_132
  minstr step_136
  minstr step_140
  minstr step_142
  minstr step_144
  minstr step_124
  minstr step_126
  minstr step_128
  minstr step_132
  minstr step_136
  minstr step_140
  minstr step_142
  minstr step_144
  minstr step_124
  minstr step_126
  minstr step_128
  minstr step_132
  minstr step_136
  minstr step_140
  minstr step_142
  minstr step_144
  arrive
  refine ⟨?_, ?_, ?_⟩
  · rw [State.word]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    simp (disch := decide_closed) only [State.store_mem_same, State.store_mem_off, State.low_byte]
    exact State.word_eq t _ (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega)
  · intro q h8 h11 h12 h13 h14 h30
    simp [*]
  · intro x hx
    rw [State.store_mem_ne _ _ (by bv_omega), State.store_mem_ne _ _ (by bv_omega),
      State.store_mem_ne _ _ (by bv_omega), State.store_mem_ne _ _ (by bv_omega),
      State.put_mem_ne _ _ (by bv_omega), State.put_mem_ne _ _ (by bv_omega),
      State.put_mem_ne _ _ (by bv_omega), State.put_mem_ne _ _ (by bv_omega)]

/-- How many bytes are summed: the length, but no more than the room. The
checksum that the trailer names is taken from the stack. -/
theorem least (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x80004206#32) :
    ∃ n t', run n t = some t' ∧ t'.pc = 0x80004210#32 ∧
      t'.get 13#5 = (if t.get 30#5 < t.get 29#5 then t.get 30#5 else t.get 29#5) ∧
      t'.get 28#5 = t.word (t.get 2#5 + 20#32) ∧
      (∀ q, q ≠ 13#5 → q ≠ 28#5 → t'.get q = t.get q) ∧ t'.mem = t.mem := by
  by_cases hlt : t.get 30#5 < t.get 29#5
  · refine ⟨3, ?_⟩
    minstr step_148
    minstr step_150
    minstr step_152
    arrive
    intro q h13 h28
    simp [*]
  · refine ⟨4, ?_⟩
    minstr step_148
    minstr step_150
    minstr step_152
    minstr step_156
    arrive
    intro q h13 h28
    simp [*]

/-- No byte to sum. -/
theorem empty (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x80004210#32)
    (h13 : t.get 13#5 = 0#32) :
    ∃ t', run 2 t = some t' ∧ t'.pc = 0x80004240#32 ∧ t'.get 12#5 = 0#32 ∧
      (∀ q, q ≠ 12#5 → t'.get q = t.get q) ∧ t'.mem = t.mem := by
  minstr step_158
  minstr step_204
  arrive
  intro q h12
  simp [*]

/-- Some bytes to sum: the first is at offset zero, and the division starts
from all ones. -/
theorem start (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x80004210#32)
    (h13 : ¬t.get 13#5 = 0#32) :
    ∃ t', run 3 t = some t' ∧ t'.pc = 0x80004216#32 ∧ t'.get 14#5 = 0#32 ∧
      t'.get 12#5 = 4294967295#32 ∧
      (∀ q, q ≠ 12#5 → q ≠ 14#5 → t'.get q = t.get q) ∧ t'.mem = t.mem := by
  minstr step_158
  minstr step_160
  minstr step_162
  arrive
  intro q h12 h14
  simp [*]

/-- A byte of the image is taken into the division. -/
theorem taken_in (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x80004216#32) :
    ∃ t', run 4 t = some t' ∧ t'.pc = 0x80004222#32 ∧
      t'.get 12#5 = t.get 12#5 ^^^ BitVec.zeroExtend 32 (t.mem (t.get 14#5 + t.get 31#5)) ∧
      t'.get 8#5 = 8#32 ∧
      (∀ q, q ≠ 8#5 → q ≠ 11#5 → q ≠ 12#5 → t'.get q = t.get q) ∧ t'.mem = t.mem := by
  minstr step_164
  minstr step_168
  minstr step_172
  minstr step_174
  arrive
  intro q h8 h11 h12
  simp [*]

/-- The seven instructions of the innermost loop: one division step, and
the count one lower. -/
theorem bit (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x80004222#32)
    (h15 : t.get 15#5 = 2197175160#32) :
    ∃ t', run 7 t = some t' ∧
      t'.pc = (if t.get 8#5 + 4294967295#32 = 0#32 then 0x80004232#32 else 0x80004222#32) ∧
      t'.get 12#5 = shift (t.get 12#5) ∧ t'.get 8#5 = t.get 8#5 + 4294967295#32 ∧
      (∀ q, q ≠ 8#5 → q ≠ 11#5 → q ≠ 12#5 → t'.get q = t.get q) ∧ t'.mem = t.mem := by
  minstr step_176
  minstr step_180
  minstr step_182
  minstr step_184
  minstr step_186
  minstr step_188
  minstr step_190
  arrive
  by_cases h : t.get 8#5 + 4294967295#32 = 0#32 <;> simp [h, shift_branchless] <;>
    (intro q h8 h11 h12; simp [*])

/-- The next byte, or none. -/
theorem next_byte (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x80004232#32) :
    ∃ t', run 2 t = some t' ∧
      t'.pc = (if t.get 14#5 + 1#32 = t.get 13#5 then 0x80004238#32 else 0x80004216#32) ∧
      t'.get 14#5 = t.get 14#5 + 1#32 ∧
      (∀ q, q ≠ 14#5 → t'.get q = t.get q) ∧ t'.mem = t.mem := by
  minstr step_192
  minstr step_194
  arrive
  by_cases h : t.get 14#5 + 1#32 = t.get 13#5 <;> simp [h] <;> (intro q h14; simp [*])

/-- After the last byte the rest of the division is inverted. -/
theorem inverted (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x80004238#32) :
    ∃ t', run 2 t = some t' ∧ t'.pc = 0x80004240#32 ∧
      t'.get 12#5 = t.get 12#5 ^^^ 4294967295#32 ∧
      (∀ q, q ≠ 12#5 → t'.get q = t.get q) ∧ t'.mem = t.mem := by
  minstr step_198
  minstr step_202
  arrive
  intro q h12
  by_cases h0 : q = 0#5 <;> simp [*]

/-- The innermost loop: as many division steps as the count in `s0` says. -/
theorem bits (n : Nat) (hn : n < 8) (t : State) (hload : Loaded t.mem entry code)
    (hpc : t.pc = 0x80004222#32) (h15 : t.get 15#5 = 2197175160#32)
    (h8 : t.get 8#5 = BitVec.ofNat 32 (n + 1)) :
    ∃ t', run (7 * (n + 1)) t = some t' ∧ t'.pc = 0x80004232#32 ∧
      t'.get 12#5 = shift^[n + 1] (t.get 12#5) ∧
      (∀ q, q ≠ 8#5 → q ≠ 11#5 → q ≠ 12#5 → t'.get q = t.get q) ∧ t'.mem = t.mem := by
  induction n generalizing t with
  | zero =>
    obtain ⟨t', hrun, hpc', h12, -, hrest, hmem⟩ := bit t hload hpc h15
    refine ⟨t', hrun, ?_, ?_, hrest, hmem⟩
    · simpa [h8] using hpc'
    · simpa using h12
  | succ n ih =>
    obtain ⟨t1, hrun, hpc1, h12, h8', hrest, hmem⟩ := bit t hload hpc h15
    have hcount : t.get 8#5 + 4294967295#32 = BitVec.ofNat 32 (n + 1) := by
      rw [h8]; bv_omega
    have hmore : BitVec.ofNat 32 (n + 1) ≠ 0#32 := by bv_omega
    rw [hcount] at hpc1 h8'
    simp only [hmore, ite_false] at hpc1
    obtain ⟨t', hrun', hpc', h12', hrest', hmem'⟩ :=
      ih (by omega) t1 (hmem ▸ hload) hpc1
        (by rw [hrest _ (by decide) (by decide) (by decide), h15]) h8'
    refine ⟨t', ?_, hpc', ?_, ?_, hmem'.trans hmem⟩
    · rw [show 7 * (n + 1 + 1) = 7 + 7 * (n + 1) by omega, run_add, hrun, Option.bind_some]
      exact hrun'
    · rw [h12', h12, ← Function.iterate_succ_apply]
    · intro q h8 h11 h12
      rw [hrest' q h8 h11 h12, hrest q h8 h11 h12]

/-- One byte of the image: taken in, divided eight times, and on to the
next. -/
theorem byte (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x80004216#32)
    (h15 : t.get 15#5 = 2197175160#32) :
    ∃ t', run 62 t = some t' ∧
      t'.pc = (if t.get 14#5 + 1#32 = t.get 13#5 then 0x80004238#32 else 0x80004216#32) ∧
      t'.get 12#5 = feed (t.get 12#5) (t.mem (t.get 14#5 + t.get 31#5)) ∧
      t'.get 14#5 = t.get 14#5 + 1#32 ∧
      (∀ q, q ≠ 8#5 → q ≠ 11#5 → q ≠ 12#5 → q ≠ 14#5 → t'.get q = t.get q) ∧ t'.mem = t.mem := by
  obtain ⟨t1, hrun1, hpc1, h12, h8, hrest1, hmem1⟩ := taken_in t hload hpc
  obtain ⟨t2, hrun2, hpc2, h12', hrest2, hmem2⟩ :=
    bits 7 (by omega) t1 (hmem1 ▸ hload) hpc1
      (by rw [hrest1 _ (by decide) (by decide) (by decide), h15]) h8
  obtain ⟨t3, hrun3, hpc3, h14, hrest3, hmem3⟩ := next_byte t2 (hmem2 ▸ hmem1 ▸ hload) hpc2
  have e14 : t2.get 14#5 = t.get 14#5 := by
    rw [hrest2 _ (by decide) (by decide) (by decide), hrest1 _ (by decide) (by decide) (by decide)]
  have e13 : t2.get 13#5 = t.get 13#5 := by
    rw [hrest2 _ (by decide) (by decide) (by decide), hrest1 _ (by decide) (by decide) (by decide)]
  refine ⟨t3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 62 = 4 + (7 * (7 + 1) + 2) by rfl, run_add, hrun1, Option.bind_some, run_add, hrun2,
      Option.bind_some]
    exact hrun3
  · rw [hpc3, e14, e13]
  · rw [hrest3 _ (by decide), h12', h12]
    rfl
  · rw [h14, e14]
  · intro q h8 h11 h12 h14
    rw [hrest3 q h14, hrest2 q h8 h11 h12, hrest1 q h8 h11 h12]
  · rw [hmem3, hmem2, hmem1]

/-- The loop over the bytes of the image. -/
theorem bytes (k : Nat) : ∀ (t : State) (i : Nat), Loaded t.mem entry code →
    t.pc = 0x80004216#32 → t.get 15#5 = 2197175160#32 → t.get 14#5 = BitVec.ofNat 32 i →
    t.get 13#5 = BitVec.ofNat 32 (i + k + 1) → i + k + 1 < 2 ^ 32 →
    ∃ t', run (62 * (k + 1)) t = some t' ∧ t'.pc = 0x80004238#32 ∧
      t'.get 12#5 = ((List.range' i (k + 1)).map fun j =>
        t.mem (BitVec.ofNat 32 j + t.get 31#5)).foldl feed (t.get 12#5) ∧
      (∀ q, q ≠ 8#5 → q ≠ 11#5 → q ≠ 12#5 → q ≠ 14#5 → t'.get q = t.get q) ∧ t'.mem = t.mem := by
  induction k with
  | zero =>
    intro t i hload hpc h15 h14 h13 hb
    obtain ⟨t1, hrun, hpc1, h12, h14', hrest, hmem⟩ := byte t hload hpc h15
    refine ⟨t1, hrun, ?_, ?_, hrest, hmem⟩
    · have : BitVec.ofNat 32 i + 1#32 = BitVec.ofNat 32 (i + 0 + 1) := by bv_omega
      rw [hpc1, h14, h13]
      simp [this]
    · rw [h12, h14]
      simp only [Nat.zero_add, List.range'_one, List.map_cons, List.map_nil, List.foldl_cons,
        List.foldl_nil]
  | succ k ih =>
    intro t i hload hpc h15 h14 h13 hb
    obtain ⟨t1, hrun, hpc1, h12, h14', hrest, hmem⟩ := byte t hload hpc h15
    have hne : ¬BitVec.ofNat 32 i + 1#32 = BitVec.ofNat 32 (i + (k + 1) + 1) := by bv_omega
    rw [h14, h13] at hpc1
    simp only [hne, ite_false] at hpc1
    obtain ⟨t2, hrun2, hpc2, h12', hrest2, hmem2⟩ :=
      ih t1 (i + 1) (hmem ▸ hload) hpc1
        (by rw [hrest _ (by decide) (by decide) (by decide) (by decide), h15])
        (by rw [h14', h14]; bv_omega)
        (by rw [hrest _ (by decide) (by decide) (by decide) (by decide), h13]; congr 1; omega)
        (by omega)
    refine ⟨t2, ?_, hpc2, ?_, ?_, ?_⟩
    · rw [show 62 * (k + 1 + 1) = 62 + 62 * (k + 1) by omega, run_add, hrun, Option.bind_some]
      exact hrun2
    · rw [h12', h12, hmem, hrest _ (by decide) (by decide) (by decide) (by decide), h14,
        (List.range'_succ : List.range' i (k + 1 + 1) = i :: List.range' (i + 1) (k + 1))]
      simp only [List.map_cons, List.foldl_cons]
    · intro q h8 h11 h12 h14
      rw [hrest2 q h8 h11 h12 h14, hrest q h8 h11 h12 h14]
    · rw [hmem2, hmem]

/-- From the count of bytes to the checksum of that many bytes of the
image. -/
theorem image (t : State) (count : Nat) (hload : Loaded t.mem entry code)
    (hpc : t.pc = 0x80004210#32) (h15 : t.get 15#5 = 2197175160#32)
    (h13 : t.get 13#5 = BitVec.ofNat 32 count) (hcount : count < 2 ^ 32) :
    ∃ n t', run n t = some t' ∧ t'.pc = 0x80004240#32 ∧
      t'.get 12#5 = checksum (bytesAt t.mem (t.get 31#5) count) ∧
      (∀ q, q ≠ 8#5 → q ≠ 11#5 → q ≠ 12#5 → q ≠ 14#5 → t'.get q = t.get q) ∧ t'.mem = t.mem := by
  cases count with
  | zero =>
    obtain ⟨t1, hrun, hpc1, h12, hrest, hmem⟩ := empty t hload hpc h13
    refine ⟨2, t1, hrun, hpc1, ?_, fun q _ _ h12 _ => hrest q h12, hmem⟩
    rw [h12]
    rfl
  | succ k =>
    have hsome : ¬t.get 13#5 = 0#32 := by rw [h13]; bv_omega
    obtain ⟨t1, hrun1, hpc1, h14, h12, hrest1, hmem1⟩ := start t hload hpc hsome
    obtain ⟨t2, hrun2, hpc2, h12', hrest2, hmem2⟩ :=
      bytes k t1 0 (hmem1 ▸ hload) hpc1 (by rw [hrest1 _ (by decide) (by decide), h15]) h14
        (by rw [hrest1 _ (by decide) (by decide), h13]; congr 1; omega) (by omega)
    obtain ⟨t3, hrun3, hpc3, h12'', hrest3, hmem3⟩ :=
      inverted t2 (hmem2 ▸ hmem1 ▸ hload) hpc2
    refine ⟨3 + (62 * (k + 1) + 2), t3, ?_, hpc3, ?_, ?_, ?_⟩
    · rw [run_add, hrun1, Option.bind_some, run_add, hrun2, Option.bind_some]
      exact hrun3
    · rw [h12'', h12', h12, hmem1, hrest1 _ (by decide) (by decide)]
      have h := fold_inverted (bytesAt t.mem (t.get 31#5) (k + 1)) 0#32
      rw [BitVec.zero_xor] at h
      rw [checksum, ← h, bytesAt, List.range_eq_range']
      simp only [BitVec.add_comm]
    · intro q h8 h11 h12 h14
      rw [hrest3 q h12, hrest2 q h8 h11 h12 h14, hrest1 q h12 h14]
    · rw [hmem3, hmem2, hmem1]

/-- The image is intact if its checksum is the one that the trailer names
and its length is at least one and at most the room. -/
theorem verdict (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x80004240#32) :
    ∃ t', run 6 t = some t' ∧
      t'.pc = (if t.get 12#5 = t.get 28#5 ∧ t.get 30#5 + 4294967295#32 < t.get 29#5
        then 0x80004252#32 else 0x80004260#32) ∧
      (∀ q, q ≠ 11#5 → q ≠ 12#5 → q ≠ 30#5 → t'.get q = t.get q) ∧ t'.mem = t.mem := by
  minstr step_206
  minstr step_208
  minstr step_212
  minstr step_216
  minstr step_220
  minstr step_222
  arrive
  by_cases h1 : t.get 12#5 = t.get 28#5 <;>
    by_cases h2 : t.get 30#5 + 4294967295#32 < t.get 29#5 <;>
    simp [h1, h2] <;> (intro q h11 h12 h30; simp [*])

/-- On to the next region, if there is one. -/
theorem advance (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x80004252#32) :
    ∃ t', run 2 t = some t' ∧
      t'.pc = (if t.get 10#5 + 20#32 = t.get 7#5 then 0x80004258#32 else 0x8000419a#32) ∧
      t'.get 10#5 = t.get 10#5 + 20#32 ∧
      (∀ q, q ≠ 10#5 → t'.get q = t.get q) ∧ t'.mem = t.mem := by
  minstr step_224
  minstr step_226
  arrive
  by_cases h : t.get 10#5 + 20#32 = t.get 7#5 <;> simp [h] <;> (intro q h10; simp [*])

/-- Every region was intact. -/
theorem yes (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x80004258#32) :
    ∃ t', run 2 t = some t' ∧ t'.pc = 0x80004262#32 ∧ t'.get 10#5 = 1#32 ∧
      (∀ q, q ≠ 10#5 → t'.get q = t.get q) ∧ t'.mem = t.mem := by
  minstr step_230
  minstr step_232
  arrive
  intro q h10
  by_cases h0 : q = 0#5 <;> simp [*]

/-- A region was not. -/
theorem no (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x80004260#32) :
    ∃ t', run 1 t = some t' ∧ t'.pc = 0x80004262#32 ∧ t'.get 10#5 = 0#32 ∧
      (∀ q, q ≠ 10#5 → t'.get q = t.get q) ∧ t'.mem = t.mem := by
  minstr step_238
  arrive
  intro q h10
  simp [*]

/-- The two saved registers and the stack pointer are as before, and the
caller goes on. -/
theorem leave (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x80004262#32) :
    ∃ t', run 4 t = some t' ∧ t'.pc = t.get 1#5 &&& ~~~1#32 ∧
      t'.get 8#5 = t.word (t.get 2#5 + 28#32) ∧ t'.get 9#5 = t.word (t.get 2#5 + 24#32) ∧
      t'.get 2#5 = t.get 2#5 + 32#32 ∧
      (∀ q, q ≠ 2#5 → q ≠ 8#5 → q ≠ 9#5 → t'.get q = t.get q) ∧ t'.mem = t.mem := by
  minstr step_240
  minstr step_242
  minstr step_244
  minstr step_246
  arrive
  intro q h2 h8 h9
  by_cases h0 : q = 0#5 <;> simp [*]

/-! ## What holds between the blocks -/

/-- The registers that the code for one region uses for itself. -/
abbrev scratch (q : Reg) : Prop :=
  q = 8#5 ∨ q = 11#5 ∨ q = 12#5 ∨ q = 13#5 ∨ q = 14#5 ∨ q = 28#5 ∨ q = 29#5 ∨ q = 30#5 ∨ q = 31#5

/-- What a block says about the registers it leaves alone, for every
register that is not scratch. -/
macro "unscratched " h:ident : tactic =>
  `(tactic| (intro q hq; simp only [scratch, not_or] at hq;
             apply $h <;> simp only [ne_eq, hq, not_false_eq_true]))

/-- What the loop over the regions relies on at every block: the code is
loaded and clear of the frame, and six registers hold what the entry put
there. -/
structure Ready (t : State) : Prop where
  loaded : Loaded t.mem entry code
  clear : Clear (t.get 2#5) entry code.size
  t1 : t.get 6#5 = 2#32
  a6 : t.get 16#5 = 8#32
  a7 : t.get 17#5 = 1#32
  t0 : t.get 5#5 = 3#32
  a5 : t.get 15#5 = 2197175160#32
  s1 : t.get 9#5 = t.get 2#5 + 20#32

theorem Ready.keep {t u : State} (r : Ready t)
    (hregs : ∀ q, ¬scratch q → q ≠ 10#5 → u.get q = t.get q)
    (hmem : ∀ x, 20 ≤ (x - (t.get 2#5 + 4#32)).toNat → u.mem x = t.mem x) : Ready u where
  loaded := fun i hi => by
    rw [hmem _ (by have := r.clear.out i hi; bv_omega), r.loaded i hi]
  clear := by rw [hregs _ (by decide) (by decide)]; exact r.clear
  t1 := by rw [hregs _ (by decide) (by decide), r.t1]
  a6 := by rw [hregs _ (by decide) (by decide), r.a6]
  a7 := by rw [hregs _ (by decide) (by decide), r.a7]
  t0 := by rw [hregs _ (by decide) (by decide), r.t0]
  a5 := by rw [hregs _ (by decide) (by decide), r.a5]
  s1 := by rw [hregs _ (by decide) (by decide), hregs 2#5 (by decide) (by decide), r.s1]

/-- From `t` to `u` only scratch registers have changed, and of the memory
only the 20 bytes of the frame from its fourth on. -/
structure Kept (t u : State) : Prop where
  regs : ∀ q, ¬scratch q → u.get q = t.get q
  mem : ∀ x, 20 ≤ (x - (t.get 2#5 + 4#32)).toNat → u.mem x = t.mem x

theorem Kept.then {t u v : State} (h : Kept t u) (hregs : ∀ q, ¬scratch q → v.get q = u.get q)
    (hmem : ∀ x, 20 ≤ (x - (u.get 2#5 + 4#32)).toNat → v.mem x = u.mem x) : Kept t v :=
  ⟨fun q hq => (hregs q hq).trans (h.regs q hq),
   fun x hx => (hmem x (by rw [h.regs 2#5 (by decide)]; exact hx)).trans (h.mem x hx)⟩

theorem Kept.ready {t u : State} (h : Kept t u) (r : Ready t) : Ready u :=
  r.keep (fun q hq _ => h.regs q hq) h.mem

theorem Kept.byte {t u : State} (h : Kept t u) {x : Word} (hx : 32 ≤ (x - t.get 2#5).toNat) :
    u.mem x = t.mem x :=
  h.mem x (by bv_omega)

theorem Kept.word {t u : State} (h : Kept t u) {a : Word} (ha : Clear (t.get 2#5) a 4) :
    u.word a = t.word a := by
  have h0 := ha.out 0 (by decide)
  have h1 := ha.out 1 (by decide)
  have h2 := ha.out 2 (by decide)
  have h3 := ha.out 3 (by decide)
  simp only [State.word]
  rw [h.mem (a + 3) (by bv_omega), h.mem (a + 2) (by bv_omega), h.mem (a + 1) (by bv_omega),
    h.mem a (by bv_omega)]

theorem word_of_mem {t u : State} (h : u.mem = t.mem) (a : Word) : u.word a = t.word a := by
  simp only [State.word, h]

theorem bytesAt_congr {m m' : Word → BitVec 8} {a : Word} {n : Nat}
    (h : ∀ j, j < n → m (a + BitVec.ofNat 32 j) = m' (a + BitVec.ofNat 32 j)) :
    bytesAt m a n = bytesAt m' a n :=
  List.map_congr_left fun j hj => h j (List.mem_range.mp hj)

/-! ## One region -/

/-- The memory from `base` with `size` bytes holds an image and its trailer
(ADR 0022; `intact` in `dertos-kernel`): there is room for the two words of
the trailer; the first of them, the length of the image, is at least one
and at most the room before the trailer; and the second is the checksum of
that many bytes from `base` on. -/
def Intact (s : State) (base size : Word) : Prop :=
  ¬size < 8#32 ∧ 0#32 < s.word (base + (size - 8#32)) ∧
    s.word (base + (size - 8#32)) ≤ size - 8#32 ∧
    checksum (bytesAt s.mem base (s.word (base + (size - 8#32))).toNat) =
      s.word (base + (size - 4#32))

set_option maxHeartbeats 1000000 in
/-- The code for one region, from the state `t` at its first instruction to
the place where the next region is taken or to the place where the answer
becomes no. The region is described by 20 bytes at the address in `a0`:
its base is the word at 8, its size the word at 12, and the byte at 17 is 2
if it holds code. -/
theorem region (t : State) (r : Ready t) (hpc : t.pc = 0x8000419a#32)
    (hregion : t.mem (t.get 10#5 + 17#32) = 2#8 →
      Clear (t.get 2#5) (t.word (t.get 10#5 + 8#32)) (t.word (t.get 10#5 + 12#32)).toNat) :
    ∃ n u, run n t = some u ∧ Kept t u ∧ u.get 10#5 = t.get 10#5 ∧
      (u.pc = 0x80004252#32 ∧ (t.mem (t.get 10#5 + 17#32) = 2#8 →
          Intact t (t.word (t.get 10#5 + 8#32)) (t.word (t.get 10#5 + 12#32))) ∨
       u.pc = 0x80004260#32 ∧ t.mem (t.get 10#5 + 17#32) = 2#8 ∧
          ¬Intact t (t.word (t.get 10#5 + 8#32)) (t.word (t.get 10#5 + 12#32))) := by
  by_cases hacc : t.mem (t.get 10#5 + 17#32) = 2#8
  swap
  · obtain ⟨u, hrun, hpcu, hrest, hmem⟩ :=
      skip t r.loaded hpc r.t1 (by intro h; apply hacc; bv_omega)
    exact ⟨2, u, hrun, ⟨by unscratched hrest, fun x _ => by rw [hmem]⟩, hrest _ (by decide),
      Or.inl ⟨hpcu, fun h => absurd h hacc⟩⟩
  have hacc' : BitVec.zeroExtend 32 (t.mem (t.get 10#5 + 17#32)) = 2#32 := by rw [hacc]; rfl
  by_cases hsmall : t.word (t.get 10#5 + 12#32) < 8#32
  · obtain ⟨u, hrun, hpcu, hrest, hmem⟩ := small t r.loaded hpc r.t1 r.a6 hacc' hsmall
    exact ⟨4, u, hrun, ⟨by unscratched hrest, fun x _ => by rw [hmem]⟩,
      hrest _ (by decide) (by decide), Or.inr ⟨hpcu, hacc, fun h => h.1 hsmall⟩⟩
  have himage := hregion hacc
  generalize hbase : t.word (t.get 10#5 + 8#32) = base at *
  generalize hsize : t.word (t.get 10#5 + 12#32) = size at *
  -- the size
  obtain ⟨t1, hrun1, hpc1, h28, hrest1, hmem1⟩ := sized t r.loaded hpc r.t1 r.a6 hacc' (by rw [hsize]; exact hsmall)
  rw [hsize] at h28
  have K1 : Kept t t1 := ⟨by unscratched hrest1, fun x _ => by rw [hmem1]⟩
  have r1 := K1.ready r
  have sp1 : t1.get 2#5 = t.get 2#5 := K1.regs _ (by decide)
  -- the length
  have c8 : Clear (t.get 2#5) (base + (size + 4294967288#32)) 4 :=
    himage.part _ 4 (by bv_omega)
  obtain ⟨t2, hrun2, hpc2, h31, h29, hlength, hrest2, hmem2⟩ :=
    word1 t1 base size r1.loaded r1.clear hpc1 r1.t1 r1.a7 r1.t0 r1.s1
      (by rw [hrest1 _ (by decide) (by decide), word_of_mem hmem1]; exact hbase) h28
      (by rw [sp1]; exact c8)
  have K2 : Kept t t2 := K1.then (by unscratched hrest2) hmem2
  have r2 := K2.ready r
  have sp2 : t2.get 2#5 = t.get 2#5 := K2.regs _ (by decide)
  rw [sp1, word_of_mem hmem1] at hlength
  -- the checksum that the trailer names
  have c4 : Clear (t.get 2#5) (base + (size + 4294967292#32)) 4 :=
    himage.part _ 4 (by bv_omega)
  obtain ⟨t3, hrun3, hpc3, h30, hsum, hrest3, hmem3⟩ :=
    word2 t2 base size r2.loaded r2.clear hpc2 r2.t1 r2.a7 r2.t0 r2.s1 h31
      (by rw [hrest2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), h28])
      (by rw [sp2]; exact c4)
  have K3 : Kept t t3 := K2.then (by unscratched hrest3) hmem3
  have r3 := K3.ready r
  have sp3 : t3.get 2#5 = t.get 2#5 := K3.regs _ (by decide)
  rw [sp2, hlength] at h30
  rw [sp2, K2.word c4] at hsum
  -- how many bytes
  obtain ⟨n4, t4, hrun4, hpc4, h13, h28', hrest4, hmem4⟩ := least t3 r3.loaded hpc3
  have K4 : Kept t t4 := K3.then (by unscratched hrest4) (fun x _ => by rw [hmem4])
  have r4 := K4.ready r
  rw [sp3, hsum] at h28'
  rw [h30, hrest3 29#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    h29] at h13
  -- their checksum
  obtain ⟨n5, t5, hrun5, hpc5, h12, hrest5, hmem5⟩ :=
    image t4 (t4.get 13#5).toNat r4.loaded hpc4 r4.a5 (by simp) (t4.get 13#5).isLt
  have K5 : Kept t t5 := K4.then (by unscratched hrest5) (fun x _ => by rw [hmem5])
  have r5 := K5.ready r
  -- the verdict
  obtain ⟨t6, hrun6, hpc6, hrest6, hmem6⟩ := verdict t5 r5.loaded hpc5
  have K6 : Kept t t6 := K5.then (by unscratched hrest6) (fun x _ => by rw [hmem6])
  have e28 : t5.get 28#5 = t.word (base + (size + 4294967292#32)) := by
    rw [hrest5 _ (by decide) (by decide) (by decide) (by decide), h28']
  have e30 : t5.get 30#5 = t.word (base + (size + 4294967288#32)) := by
    rw [hrest5 _ (by decide) (by decide) (by decide) (by decide), hrest4 _ (by decide) (by decide),
      h30]
  have e29 : t5.get 29#5 = size + 4294967288#32 := by
    rw [hrest5 _ (by decide) (by decide) (by decide) (by decide), hrest4 _ (by decide) (by decide),
      hrest3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h29]
  have e31 : t4.get 31#5 = base := by
    rw [hrest4 _ (by decide) (by decide),
      hrest3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h31]
  generalize hlen : t.word (base + (size + 4294967288#32)) = length at *
  generalize hsm : t.word (base + (size + 4294967292#32)) = sum at *
  generalize hroom : size + 4294967288#32 = room at *
  have e8 : size - 8#32 = room := by rw [← hroom]; bv_omega
  have e4 : size - 4#32 = size + 4294967292#32 := by bv_omega
  have hbytes : bytesAt t4.mem base (t4.get 13#5).toNat = bytesAt t.mem base (t4.get 13#5).toNat := by
    apply bytesAt_congr
    intro j hj
    apply K4.byte
    have hjr : j < room.toNat := by
      rw [h13] at hj
      split at hj <;> bv_omega
    have := himage.out j (by bv_omega)
    exact this
  rw [e31, hbytes, h13] at h12
  rw [h12, e28, e30, e29] at hpc6
  have hgoal : (checksum (bytesAt t.mem base (if length < room then length else room).toNat) = sum ∧
      length + 4294967295#32 < room) ↔ Intact t base size := by
    unfold Intact
    rw [e8, e4, hlen, hsm]
    constructor
    · rintro ⟨hc, hl⟩
      have hle : length ≤ room := by bv_omega
      have hmin : (if length < room then length else room) = length := by
        split <;> bv_omega
      rw [hmin] at hc
      exact ⟨hsmall, by bv_omega, hle, hc⟩
    · rintro ⟨_, hpos, hle, hc⟩
      have hmin : (if length < room then length else room) = length := by
        split <;> bv_omega
      rw [hmin]
      exact ⟨hc, by bv_omega⟩
  refine ⟨4 + (41 + (41 + (n4 + (n5 + 6)))), t6, ?_, K6, ?_, ?_⟩
  · rw [run_add, hrun1, Option.bind_some, run_add, hrun2, Option.bind_some, run_add, hrun3,
      Option.bind_some, run_add, hrun4, Option.bind_some, run_add, hrun5, Option.bind_some]
    exact hrun6
  · exact K6.regs _ (by decide)
  · by_cases hok : checksum (bytesAt t.mem base (if length < room then length else room).toNat) = sum ∧
        length + 4294967295#32 < room
    · rw [taken _ _ hok] at hpc6
      exact Or.inl ⟨hpc6, fun _ => hgoal.mp hok⟩
    · rw [passed _ _ hok] at hpc6
      exact Or.inr ⟨hpc6, hacc, fun h => hok (hgoal.mpr h)⟩

/-! ## All regions -/

/-- Where region `i` of the table at `table` is described: 20 bytes each. -/
def record (table : Word) (i : Nat) : Word := table + BitVec.ofNat 32 (20 * i)

/-- The region that the 20 bytes at `r` describe is no code, or it holds an
intact image. -/
def Good (s : State) (r : Word) : Prop :=
  s.mem (r + 17#32) = 2#8 → Intact s (s.word (r + 8#32)) (s.word (r + 12#32))

theorem record_zero (table : Word) : record table 0 = table := by
  simp [record]

theorem record_succ (table : Word) (i : Nat) : record table i + 20#32 = record table (i + 1) := by
  unfold record
  bv_omega

theorem record_last (table : Word) (count : Nat) :
    table + (BitVec.ofNat 32 count <<< 2 + BitVec.ofNat 32 count <<< 4) = record table count := by
  unfold record
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem record_ne (table : Word) {i count : Nat} (hi : i < count) (hbound : 20 * count < 2 ^ 32) :
    ¬record table i = record table count := by
  unfold record
  have hlt : 20 * i < 2 ^ 32 := Nat.lt_trans (by omega) hbound
  intro h
  have h := congrArg BitVec.toNat ((BitVec.add_right_inj table).mp h)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound, Nat.mod_eq_of_lt hlt] at h
  omega

/-! The frame: 32 bytes below the stack pointer of the caller. -/

theorem frame_base (x : Word) : x - 32#32 = x + 4294967264#32 := by bv_omega
theorem frame_top (x : Word) : x + 4294967264#32 + 32#32 = x := by bv_omega
theorem frame_28 (x : Word) : x + 4294967264#32 + 28#32 = x + 4294967292#32 := by bv_omega
theorem frame_24 (x : Word) : x + 4294967264#32 + 24#32 = x + 4294967288#32 := by bv_omega
theorem frame_20 (x : Word) : x + 4294967284#32 = x + 4294967264#32 + 20#32 := by bv_omega

theorem count_some (c : Nat) (h : 20 * (c + 1) < 2 ^ 32) : ¬BitVec.ofNat 32 (c + 1) = 0#32 := by
  bv_omega

/-- What holds from the entry of the function to its exit, of a state `t`
on the way and the state `s` in which the function was called. -/
structure Framed (s t : State) : Prop where
  ready : Ready t
  sp : t.get 2#5 = s.get 2#5 + 4294967264#32
  last : t.get 7#5 = s.get 10#5 + (s.get 11#5 <<< 2 + s.get 11#5 <<< 4)
  saved8 : t.word (s.get 2#5 + 4294967292#32) = s.get 8#5
  saved9 : t.word (s.get 2#5 + 4294967288#32) = s.get 9#5
  rest : ∀ q, q = 1#5 ∨ q = 3#5 ∨ q = 4#5 ∨ 18#5 ≤ q ∧ q ≤ 27#5 → t.get q = s.get q
  outside : ∀ x, 32 ≤ (x - (s.get 2#5 + 4294967264#32)).toNat → t.mem x = s.mem x

theorem saved_not_scratch : ∀ q : Reg, q = 1#5 ∨ q = 3#5 ∨ q = 4#5 ∨ 18#5 ≤ q ∧ q ≤ 27#5 →
    ¬scratch q ∧ q ≠ 10#5 := by
  decide

theorem Framed.keep {s t u : State} (f : Framed s t)
    (hregs : ∀ q, ¬scratch q → q ≠ 10#5 → u.get q = t.get q)
    (hmem : ∀ x, 20 ≤ (x - (t.get 2#5 + 4#32)).toNat → u.mem x = t.mem x) : Framed s u where
  ready := f.ready.keep hregs hmem
  sp := by rw [hregs _ (by decide) (by decide), f.sp]
  last := by rw [hregs _ (by decide) (by decide), f.last]
  saved8 := by
    have hsp := f.sp
    rw [← f.saved8]
    simp only [State.word]
    rw [hmem _ (by bv_omega), hmem _ (by bv_omega), hmem _ (by bv_omega), hmem _ (by bv_omega)]
  saved9 := by
    have hsp := f.sp
    rw [← f.saved9]
    simp only [State.word]
    rw [hmem _ (by bv_omega), hmem _ (by bv_omega), hmem _ (by bv_omega), hmem _ (by bv_omega)]
  rest := fun q hq => by
    rw [hregs q (saved_not_scratch q hq).1 (saved_not_scratch q hq).2, f.rest q hq]
  outside := fun x hx => by
    have hsp := f.sp
    rw [hmem x (by bv_omega), f.outside x hx]

/-- A block that writes `a0` and nothing else. -/
theorem Framed.answer {s t u : State} (f : Framed s t) (hrest : ∀ q, q ≠ 10#5 → u.get q = t.get q)
    (hmem : u.mem = t.mem) : Framed s u :=
  f.keep (fun q _ h10 => hrest q h10) (fun x _ => by rw [hmem])

theorem Framed.word {s t : State} (f : Framed s t) {a : Word}
    (ha : Clear (s.get 2#5 + 4294967264#32) a 4) : t.word a = s.word a := by
  have h0 := ha.out 0 (by decide)
  have h1 := ha.out 1 (by decide)
  have h2 := ha.out 2 (by decide)
  have h3 := ha.out 3 (by decide)
  simp only [State.word]
  rw [f.outside (a + 3) (by bv_omega), f.outside (a + 2) (by bv_omega),
    f.outside (a + 1) (by bv_omega), f.outside a (by bv_omega)]

/-- Whether an image is intact is a matter of its region alone. -/
theorem Intact.outside {s t : State} {p base size : Word}
    (hmem : ∀ x, 32 ≤ (x - p).toNat → t.mem x = s.mem x) (hclear : Clear p base size.toNat) :
    Intact t base size ↔ Intact s base size := by
  unfold Intact
  by_cases hsmall : size < 8#32
  · simp [hsmall]
  have word : ∀ off : Word, off.toNat + 4 ≤ size.toNat → t.word (base + off) = s.word (base + off) := by
    intro off hoff
    have c := hclear.part off 4 hoff
    have h0 := c.out 0 (by decide)
    have h1 := c.out 1 (by decide)
    have h2 := c.out 2 (by decide)
    have h3 := c.out 3 (by decide)
    simp only [State.word]
    rw [hmem (base + off + 3) (by bv_omega), hmem (base + off + 2) (by bv_omega),
      hmem (base + off + 1) (by bv_omega), hmem (base + off) (by bv_omega)]
  rw [word (size - 8#32) (by bv_omega), word (size - 4#32) (by bv_omega)]
  have bytes : s.word (base + (size - 8#32)) ≤ size - 8#32 →
      bytesAt t.mem base (s.word (base + (size - 8#32))).toNat =
        bytesAt s.mem base (s.word (base + (size - 8#32))).toNat := by
    intro hle
    apply bytesAt_congr
    intro j hj
    exact hmem _ (hclear.out j (by bv_omega))
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, by rw [← bytes h3]; exact h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, by rw [bytes h3]; exact h4⟩

/-- The code for one region, said of the memory in which the function was
called. -/
theorem one (s t : State) (count i : Nat) (hbound : 20 * count < 2 ^ 32)
    (htable : Clear (s.get 2#5 + 4294967264#32) (s.get 10#5) (20 * count))
    (himages : ∀ i, i < count → s.mem (record (s.get 10#5) i + 17#32) = 2#8 →
      Clear (s.get 2#5 + 4294967264#32) (s.word (record (s.get 10#5) i + 8#32))
        (s.word (record (s.get 10#5) i + 12#32)).toNat)
    (f : Framed s t) (hpc : t.pc = 0x8000419a#32) (h10 : t.get 10#5 = record (s.get 10#5) i)
    (hi : i < count) :
    ∃ n u, run n t = some u ∧ Framed s u ∧ u.get 10#5 = t.get 10#5 ∧
      (u.pc = 0x80004252#32 ∧ Good s (record (s.get 10#5) i) ∨
       u.pc = 0x80004260#32 ∧ ¬Good s (record (s.get 10#5) i)) := by
  have hrec : Clear (s.get 2#5 + 4294967264#32) (record (s.get 10#5) i) 20 :=
    htable.part _ 20 (by simp only [BitVec.toNat_ofNat]; omega)
  have himage := himages i hi
  generalize record (s.get 10#5) i = r at *
  have eacc : t.mem (r + 17#32) = s.mem (r + 17#32) := f.outside _ (hrec.out 17 (by decide))
  have ebase : t.word (r + 8#32) = s.word (r + 8#32) := f.word (hrec.part 8#32 4 (by decide))
  have esize : t.word (r + 12#32) = s.word (r + 12#32) := f.word (hrec.part 12#32 4 (by decide))
  obtain ⟨n, u, hrun, k, hu10, hcase⟩ :=
    region t f.ready hpc (by
      rw [h10, eacc, ebase, esize, f.sp]
      exact himage)
  rw [h10, eacc, ebase, esize] at hcase
  refine ⟨n, u, hrun, f.keep (fun q hq _ => k.regs q hq) k.mem, hu10, ?_⟩
  rcases hcase with ⟨hpcu, hgood⟩ | ⟨hpcu, hcode, hbad⟩
  · exact Or.inl ⟨hpcu, fun hc => (Intact.outside f.outside (himage hc)).mp (hgood hc)⟩
  · exact Or.inr ⟨hpcu, fun g => hbad ((Intact.outside f.outside (himage hcode)).mpr (g hcode))⟩

/-- The answer is no. -/
theorem refused {s t : State} (f : Framed s t) (hpc : t.pc = 0x80004260#32) :
    ∃ u, run 1 t = some u ∧ u.pc = 0x80004262#32 ∧ Framed s u ∧ u.get 10#5 = 0#32 := by
  obtain ⟨u, hrun, hpcu, h10, hrest, hmem⟩ := no t f.ready.loaded hpc
  exact ⟨u, hrun, hpcu, f.answer hrest hmem, h10⟩

/-- The loop over the regions, from region `i` on, with `k` more after it. -/
theorem regions (s : State) (count : Nat) (hbound : 20 * count < 2 ^ 32)
    (hcount : s.get 11#5 = BitVec.ofNat 32 count)
    (htable : Clear (s.get 2#5 + 4294967264#32) (s.get 10#5) (20 * count))
    (himages : ∀ i, i < count → s.mem (record (s.get 10#5) i + 17#32) = 2#8 →
      Clear (s.get 2#5 + 4294967264#32) (s.word (record (s.get 10#5) i + 8#32))
        (s.word (record (s.get 10#5) i + 12#32)).toNat)
    (k : Nat) : ∀ (t : State) (i : Nat), Framed s t → t.pc = 0x8000419a#32 →
      t.get 10#5 = record (s.get 10#5) i → i + k + 1 = count →
      ∃ n u, run n t = some u ∧ u.pc = 0x80004262#32 ∧ Framed s u ∧
        (u.get 10#5 = 1#32 ∧ (∀ j, i ≤ j → j < count → Good s (record (s.get 10#5) j)) ∨
         u.get 10#5 = 0#32 ∧ ¬∀ j, i ≤ j → j < count → Good s (record (s.get 10#5) j)) := by
  induction k with
  | zero =>
    intro t i f hpc h10 hi
    obtain ⟨n1, t1, hrun1, f1, h10', hcase⟩ :=
      one s t count i hbound htable himages f hpc h10 (by omega)
    rcases hcase with ⟨hpc1, hgood⟩ | ⟨hpc1, hbad⟩
    · obtain ⟨t2, hrun2, hpc2, h10'', hrest2, hmem2⟩ := advance t1 f1.ready.loaded hpc1
      have hlast : t1.get 10#5 + 20#32 = t1.get 7#5 := by
        rw [h10', h10, record_succ, f1.last, hcount, record_last]
        congr 1
      rw [taken _ _ hlast] at hpc2
      have f2 := f1.answer hrest2 hmem2
      obtain ⟨t3, hrun3, hpc3, h1, hrest3, hmem3⟩ := yes t2 f2.ready.loaded hpc2
      refine ⟨n1 + (2 + 2), t3, ?_, hpc3, f2.answer hrest3 hmem3, Or.inl ⟨h1, ?_⟩⟩
      · rw [run_add, hrun1, Option.bind_some, run_add, hrun2, Option.bind_some]
        exact hrun3
      · intro j hij hj
        have : j = i := by omega
        rw [this]
        exact hgood
    · obtain ⟨t2, hrun2, hpc2, f2, h0⟩ := refused f1 hpc1
      refine ⟨n1 + 1, t2, ?_, hpc2, f2, Or.inr ⟨h0, fun h => hbad (h i (Nat.le_refl i) (by omega))⟩⟩
      rw [run_add, hrun1, Option.bind_some]
      exact hrun2
  | succ k ih =>
    intro t i f hpc h10 hi
    obtain ⟨n1, t1, hrun1, f1, h10', hcase⟩ :=
      one s t count i hbound htable himages f hpc h10 (by omega)
    rcases hcase with ⟨hpc1, hgood⟩ | ⟨hpc1, hbad⟩
    · obtain ⟨t2, hrun2, hpc2, h10'', hrest2, hmem2⟩ := advance t1 f1.ready.loaded hpc1
      have hnext : t1.get 10#5 + 20#32 = record (s.get 10#5) (i + 1) := by
        rw [h10', h10, record_succ]
      have hmore : ¬t1.get 10#5 + 20#32 = t1.get 7#5 := by
        rw [hnext, f1.last, hcount, record_last]
        exact record_ne _ (by omega) hbound
      rw [passed _ _ hmore] at hpc2
      have f2 := f1.answer hrest2 hmem2
      obtain ⟨n3, t3, hrun3, hpc3, f3, hcase3⟩ :=
        ih t2 (i + 1) f2 hpc2 (by rw [h10'', hnext]) (by omega)
      refine ⟨n1 + (2 + n3), t3, ?_, hpc3, f3, ?_⟩
      · rw [run_add, hrun1, Option.bind_some, run_add, hrun2, Option.bind_some]
        exact hrun3
      · rcases hcase3 with ⟨h1, hall⟩ | ⟨h0, hnot⟩
        · refine Or.inl ⟨h1, fun j hij hj => ?_⟩
          by_cases hji : j = i
          · rw [hji]
            exact hgood
          · exact hall j (by omega) hj
        · exact Or.inr ⟨h0, fun h => hnot fun j hij hj => h j (by omega) hj⟩
    · obtain ⟨t2, hrun2, hpc2, f2, h0⟩ := refused f1 hpc1
      refine ⟨n1 + 1, t2, ?_, hpc2, f2, Or.inr ⟨h0, fun h => hbad (h i (Nat.le_refl i) (by omega))⟩⟩
      rw [run_add, hrun1, Option.bind_some]
      exact hrun2

/-! ## The function -/

theorem kept_saved : ∀ r, kept r → r = 2#5 ∨ r = 8#5 ∨ r = 9#5 ∨
    (r ≠ 2#5 ∧ r ≠ 8#5 ∧ r ≠ 9#5 ∧ r ≠ 10#5 ∧ (r = 1#5 ∨ r = 3#5 ∨ r = 4#5 ∨ 18#5 ≤ r ∧ r ≤ 27#5)) := by
  unfold kept
  decide

theorem saved_untouched : ∀ q : Reg, q = 1#5 ∨ q = 3#5 ∨ q = 4#5 ∨ 18#5 ≤ q ∧ q ≤ 27#5 →
    q ≠ 2#5 ∧ q ≠ 5#5 ∧ q ≠ 6#5 ∧ q ≠ 7#5 ∧ q ≠ 9#5 ∧ q ≠ 12#5 ∧ q ≠ 13#5 ∧ q ≠ 15#5 ∧ q ≠ 16#5 ∧
      q ≠ 17#5 := by
  decide

/-- **`images_intact` as bytes.** The 248 bytes are loaded and the machine
is at the first of them, with the address of a table of `count` regions in
`a0` and `count` in `a1`. The 32 bytes below the stack pointer, the frame
that the code makes for itself, hold none of the code, of the table, or of
a region that the table calls code.

Then the machine comes back to its caller, with 1 in `a0` if every region
of the table is no code or holds an intact image, and with 0 if one does
not. It has changed no memory outside that frame and no register that a
function keeps. -/
theorem images_intact (s : State) (count : Nat)
    (hload : Loaded s.mem entry code) (hpc : s.pc = entry)
    (hcount : s.get 11#5 = BitVec.ofNat 32 count) (hbound : 20 * count < 2 ^ 32)
    (hcode : Clear (s.get 2#5 - 32#32) entry code.size)
    (htable : Clear (s.get 2#5 - 32#32) (s.get 10#5) (20 * count))
    (himages : ∀ i, i < count → s.mem (record (s.get 10#5) i + 17#32) = 2#8 →
      Clear (s.get 2#5 - 32#32) (s.word (record (s.get 10#5) i + 8#32))
        (s.word (record (s.get 10#5) i + 12#32)).toNat) :
    ∃ n s', run n s = some s' ∧ s'.pc = s.get 1#5 &&& ~~~1#32 ∧
      (s'.get 10#5 = 1#32 ∧ (∀ i, i < count → Good s (record (s.get 10#5) i)) ∨
       s'.get 10#5 = 0#32 ∧ ¬∀ i, i < count → Good s (record (s.get 10#5) i)) ∧
      (∀ x, 32 ≤ (x - (s.get 2#5 - 32#32)).toNat → s'.mem x = s.mem x) ∧
      ∀ r, kept r → s'.get r = s.get r := by
  rw [frame_base] at hcode htable himages ⊢
  cases count with
  | zero =>
    obtain ⟨s', hrun, hpc', h10, hrest, hmem⟩ := no_regions s hload hpc hcount
    refine ⟨3, s', hrun, hpc', Or.inl ⟨h10, fun i hi => absurd hi (Nat.not_lt_zero i)⟩,
      fun x _ => by rw [hmem], fun r hr => hrest r ?_⟩
    rcases kept_saved r hr with h | h | h | h
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide
    · exact h.2.2.2.1
  | succ c =>
    have hsome : ¬s.get 11#5 = 0#32 := by rw [hcount]; exact count_some c hbound
    obtain ⟨t, hrun0, hpc0, h2, h9, h6, h16, h17, h5, h15, h7, hs8, hs9, hrest0, hmem0⟩ :=
      enter s hload hcode hpc hsome
    have f : Framed s t :=
      { ready :=
          { loaded := fun i hi => by rw [hmem0 _ (hcode.out i hi), hload i hi]
            clear := by rw [h2]; exact hcode
            t1 := h6, a6 := h16, a7 := h17, t0 := h5, a5 := h15
            s1 := by rw [h9, h2, frame_20] }
        sp := h2, last := h7, saved8 := hs8, saved9 := hs9
        rest := fun q hq => by
          obtain ⟨a, b, c, d, e, f, g, h, i, j⟩ := saved_untouched q hq
          exact hrest0 q a b c d e f g h i j
        outside := hmem0 }
    obtain ⟨n, u, hrun, hpcu, fu, hres⟩ :=
      regions s (c + 1) hbound hcount htable himages c t 0 f hpc0
        (by rw [hrest0 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide), record_zero]) (by omega)
    obtain ⟨s', hrun', hpc', h8', h9', h2', hrest', hmem'⟩ := leave u fu.ready.loaded hpcu
    refine ⟨15 + (n + 4), s', ?_, ?_, ?_, ?_, ?_⟩
    · rw [run_add, hrun0, Option.bind_some, run_add, hrun, Option.bind_some]
      exact hrun'
    · rw [hpc', fu.rest _ (Or.inl rfl)]
    · rw [hrest' _ (by decide) (by decide) (by decide)]
      rcases hres with ⟨h1, hall⟩ | ⟨h0, hnot⟩
      · exact Or.inl ⟨h1, fun i hi => hall i (Nat.zero_le i) hi⟩
      · exact Or.inr ⟨h0, fun h => hnot fun j _ hj => h j hj⟩
    · intro x hx
      rw [hmem', fu.outside x hx]
    · intro r hr
      rcases kept_saved r hr with h | h | h | ⟨n2, n8, n9, -, h⟩
      · rw [h, h2', fu.sp, frame_top]
      · rw [h, h8', fu.sp, frame_28, fu.saved8]
      · rw [h, h9', fu.sp, frame_24, fu.saved9]
      · rw [hrest' r n2 n8 n9, fu.rest r h]

end MC.Proof.Kernel

#print axioms MC.Proof.Kernel.images_intact
