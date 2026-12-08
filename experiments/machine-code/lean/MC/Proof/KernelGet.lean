import MC.Image.KernelGet
import MC.Proof.KernelMemcmp
import MC.Proof.KernelMemcpy

/-!
# The bytes of `Twice::get` in a kernel image

The kernel keeps what it must not lose twice, the second time with every
bit inverted (`dertos_kernel::twice`, REQ-KRN-004). `get` gives the value
only if the two copies still fit. This is `get` for the registers of a
task: 50 instructions with a loop that inverts 31 words into a frame of
272 bytes, and three calls, two of `memcpy` and one of `memcmp`.
-/

open MC MC.Image.KernelGet

namespace MC.Proof.KernelGet

/-- The four bytes that `f` says of the places from `x` on, as a word. -/
def wordOf (f : Word → BitVec 8) (x : Word) : Word := f (x + 3) ++ f (x + 2) ++ f (x + 1) ++ f x

/-- The loop: `k + 1` words from the address in `a2` are stored inverted
at the address in `a1`; `a0` holds the address after the last of them. -/
theorem mirrored (f : Word → BitVec 8) (k : Nat) : ∀ t : State, Loaded t.mem entry code →
    t.pc = 0x800043b8#32 → t.get 10#5 = t.get 12#5 + BitVec.ofNat 32 (4 * (k + 1)) →
    4 * (k + 1) < 2 ^ 32 → Apart entry code.size (t.get 11#5) (4 * (k + 1)) →
    Apart (t.get 11#5) (4 * (k + 1)) (t.get 12#5) (4 * (k + 1)) →
    (∀ i, i < k + 1 → wordOf f (t.get 11#5 + BitVec.ofNat 32 (4 * i)) =
      ~~~t.word (t.get 12#5 + BitVec.ofNat 32 (4 * i))) →
    Leads t fun u => ∃ j13, u = (((((t.patch (t.get 11#5) (4 * (k + 1)) f).set 11#5
      (t.get 11#5 + BitVec.ofNat 32 (4 * (k + 1)))).set 12#5 (t.get 10#5)).set 13#5 j13).set
      14#5 (t.get 10#5)).jump 0x800043cc#32 := by
  induction k with
  | zero =>
    intro t hload hpc h10 _ hct hap hf
    walk_to 0x800043cc#32
    arrive
    have h0 := hf 0 (by omega)
    rw [show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero, BitVec.add_zero] at h0
    simp only [wordOf] at h0
    rw [State.flipped, ← h0, h10, ← State.patch_put _ _ 0 f (by omega), State.patch_zero]
    exact ⟨_, rfl⟩
  | succ k ih =>
    intro t hload hpc h10 hk hct hap hf
    mstep
    walk_to 0x800043b8#32
    subst_vars
    refine Leads.then (ih _ (by is_loaded) (by tidy) (by tidy; bv_omega) (by omega)
      (by tidy; exact hct.of_part (by bv_omega))
      (by tidy; exact (hap.shift 4#32).less (by omega) (by omega))
      (fun i hi => ?_)) ?_
    · tidy
      have h := hf (i + 1) (by omega)
      rw [show BitVec.ofNat 32 (4 * (i + 1)) = 4#32 + BitVec.ofNat 32 (4 * i) by bv_omega] at h
      rw [h, State.put_word_ne _ _ (by have := hap.after; have := hap.before; bv_omega)]
    · rintro u ⟨j13, rfl⟩
      arrive
      tidy
      have h0 := hf 0 (by omega)
      rw [show BitVec.ofNat 32 (4 * 0) = 0#32 from rfl, BitVec.add_zero, BitVec.add_zero] at h0
      simp only [wordOf] at h0
      rw [State.flipped, ← h0, State.patch_put _ _ _ f (by omega),
        show 4 * (k + 1) + 4 = 4 * (k + 1 + 1) by omega,
        show 4#32 + BitVec.ofNat 32 (4 * (k + 1)) = BitVec.ofNat 32 (4 * (k + 1 + 1)) by bv_omega]
      exact ⟨_, rfl⟩

/-- What the loop stores at `a`: the bytes from `b` on, each inverted. -/
def inverted (s : State) (a b : Word) : Word → BitVec 8 := fun x => ~~~s.mem (b + (x - a))

theorem not_four (a b c d : BitVec 8) : ~~~(a ++ b ++ c ++ d) = ~~~a ++ ~~~b ++ ~~~c ++ ~~~d := by
  simp only [BitVec.not_append]

theorem wordOf_inverted (s : State) (a b x : Word) :
    wordOf (inverted s a b) x = ~~~s.word (b + (x - a)) := by
  simp only [wordOf, inverted, State.word]
  rw [show b + (x + 3 - a) = b + (x - a) + 3 by bv_omega,
    show b + (x + 2 - a) = b + (x - a) + 2 by bv_omega,
    show b + (x + 1 - a) = b + (x - a) + 1 by bv_omega]
  exact (not_four _ _ _ _).symm

/-- A register that a function keeps is one of the four that this one
saves and gives back, or one that neither it nor what it calls writes. -/
theorem kept_cases : ∀ r, kept r → r = 2#5 ∨ r = 8#5 ∨ r = 9#5 ∨ r = 18#5 ∨
    (r ≠ 1#5 ∧ r ≠ 2#5 ∧ r ≠ 5#5 ∧ r ≠ 6#5 ∧ r ≠ 8#5 ∧ r ≠ 9#5 ∧ r ≠ 10#5 ∧ r ≠ 11#5 ∧ r ≠ 12#5 ∧
      r ≠ 13#5 ∧ r ≠ 14#5 ∧ r ≠ 15#5 ∧ r ≠ 16#5 ∧ r ≠ 17#5 ∧ r ≠ 18#5) := by
  unfold kept
  decide

/-- The machine after the first call has returned: the frame, 272 bytes
below the stack pointer, holds the four registers that are given back at
the end and the first 124 bytes of the value, inverted; nothing else in
memory has changed. -/
structure Mirrored (s u : State) : Prop where
  pc : u.pc = 0x800043de#32
  sp : u.get 2#5 = s.get 2#5 - 272#32
  s0 : u.get 8#5 = s.word (s.get 11#5 + 124#32)
  s1 : u.get 9#5 = s.get 11#5
  s2 : u.get 18#5 = s.get 10#5
  others : ∀ r, kept r → r ≠ 2#5 → r ≠ 8#5 → r ≠ 9#5 → r ≠ 18#5 → u.get r = s.get r
  ra : u.word (s.get 2#5 - 4#32) = s.get 1#5
  r8 : u.word (s.get 2#5 - 8#32) = s.get 8#5
  r9 : u.word (s.get 2#5 - 12#32) = s.get 9#5
  r18 : u.word (s.get 2#5 - 16#32) = s.get 18#5
  image : ∀ i, i < 124 →
    u.mem (s.get 2#5 - 268#32 + BitVec.ofNat 32 i) = ~~~s.mem (s.get 11#5 + BitVec.ofNat 32 i)
  rest : ∀ x, 272 ≤ (x - (s.get 2#5 - 272#32)).toNat → u.mem x = s.mem x

/-- One of the four words at the top of the frame, read after the loop and
the call have written below them. -/
macro "saved" : tactic =>
  `(tactic| (simp only [State.jump_word, State.set_word]
             rw [State.copy_word_ne _ _ _ (by bv_omega), State.patch_word_ne _ _ _ (by bv_omega)]
             simp (disch := first | bv_omega | fail) only [State.put_word_same, State.put_word_ne,
               show ∀ x : Word, x - 4#32 = x + 4294967292#32 from fun x => by bv_omega,
               show ∀ x : Word, x - 8#32 = x + 4294967288#32 from fun x => by bv_omega,
               show ∀ x : Word, x - 12#32 = x + 4294967284#32 from fun x => by bv_omega,
               show ∀ x : Word, x - 16#32 = x + 4294967280#32 from fun x => by bv_omega]))

/-- From the entry to the return of the first call. -/
theorem mirrors (s : State) (hload : Loaded s.mem entry code)
    (hcopy : Loaded s.mem Image.KernelMemcpy.entry Image.KernelMemcpy.code) (hpc : s.pc = entry)
    (hcf : Apart entry code.size (s.get 2#5 - 272#32) 272)
    (hpf : Apart Image.KernelMemcpy.entry Image.KernelMemcpy.code.size (s.get 2#5 - 272#32) 272)
    (hfs : Apart (s.get 2#5 - 272#32) 272 (s.get 11#5) 256) (hsp : 272 ≤ (s.get 2#5).toNat) :
    Leads s (Mirrored s) := by
  replace hpc : s.pc = 0x8000439c#32 := hpc
  walk_to 0x800043b8#32
  have hf := hfs.after
  have hb := hfs.before
  have hin : Apart (s.get 2#5 + 4294967156#32) 124 (s.get 11#5) 124 :=
    (hfs.part (k := 124) (by bv_omega) (by omega)).less (by omega) (by omega)
  refine Leads.then (mirrored (inverted s (s.get 2#5 + 4294967156#32) (s.get 11#5)) 30 _
    (by is_loaded) (by tidy) (by tidy) (by omega) (by tidy; exact hcf.of_part (by bv_omega))
    (by tidy) (fun i hi => ?_)) ?_
  · tidy
    rw [wordOf_inverted, State.put_word_ne _ _ (by bv_omega), State.put_word_ne _ _ (by bv_omega),
      State.put_word_ne _ _ (by bv_omega), State.put_word_ne _ _ (by bv_omega)]
    congr 2
    bv_omega
  · rintro u ⟨j13, rfl⟩
    tidy
    walk_to 0x800043d6#32
    rename_i v hv
    rw [State.patch_word_ne _ _ _ (by bv_omega), State.put_word_ne _ _ (by bv_omega),
      State.put_word_ne _ _ (by bv_omega), State.put_word_ne _ _ (by bv_omega),
      State.put_word_ne _ _ (by bv_omega)] at hv
    subst hv
    walk_to 0x800066f2#32
    refine Leads.then (KernelMemcpy.memcpy_bytes _ 124 (by is_loaded)
      (by simp only [State.jump_pc]; rfl) (by tidy) (by tidy; bv_omega)
      (by tidy; exact hpf.of_part (by bv_omega)) (by tidy; exact ⟨by bv_omega, by bv_omega⟩)
      (by tidy; right; bv_omega)) ?_
    rintro u ⟨j5, j6, j11, j12, j13, j14, j15, j16, j17, rfl⟩
    tidy
    arrive
    have e : (4 * (30 + 1) : Nat) = 124 := rfl
    rw [e]
    refine ⟨rfl, ?_, ?_, ?_, ?_, fun r hr n2 n8 n9 n18 => ?_, ?_, ?_, ?_, ?_, fun i hi => ?_,
      fun x hx => ?_⟩
    · tidy; bv_omega
    · tidy
    · tidy
    · tidy
    · rcases kept_cases r hr with h | h | h | h | ⟨n1, _, n5, n6, _, _, n10, n11, n12, n13, n14,
        n15, n16, n17, _⟩
      · exact absurd h n2
      · exact absurd h n8
      · exact absurd h n9
      · exact absurd h n18
      · simp only [State.jump_get, State.set_get, State.copy_get, State.patch_get, State.put_get,
          n1, n2, n5, n6, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, reduceIte]
    · saved
    · saved
    · saved
    · saved
    · have c1 : (s.get 2#5 - 268#32 + BitVec.ofNat 32 i - (s.get 2#5 + 4294967028#32)).toNat <
          124 := by bv_omega
      have c2 : (s.get 2#5 + 4294967156#32 + (s.get 2#5 - 268#32 + BitVec.ofNat 32 i -
          (s.get 2#5 + 4294967028#32)) - (s.get 2#5 + 4294967156#32)).toNat < 124 := by bv_omega
      simp only [State.jump_mem, State.set_mem, State.copy_mem, State.patch_mem, c1, c2, reduceIte,
        inverted]
      congr 2
      bv_omega
    · have c1 : ¬(x - (s.get 2#5 + 4294967028#32)).toNat < 124 := by bv_omega
      have c2 : ¬(x - (s.get 2#5 + 4294967156#32)).toNat < 124 := by bv_omega
      simp only [State.jump_mem, State.set_mem, State.copy_mem, State.patch_mem, c1, c2, reduceIte]
      simp (disch := first | bv_omega | fail) only [State.put_mem_ne]

/-! ## The comparison and the two ends -/

/-- Two words whose exclusive or is all ones: the one is the other,
inverted. -/
theorem xor_ones {a b : Word} : a ^^^ b = 4294967295#32 ↔ a = ~~~b := by
  constructor
  · intro h
    have e : a = (a ^^^ b) ^^^ b := by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    rw [e, h, BitVec.xor_comm, State.flipped]
  · intro h
    rw [h, BitVec.xor_comm, ← State.flipped, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- Two words are equal exactly if their four bytes are. -/
theorem four_eq {a b c d a' b' c' d' : BitVec 8} :
    a ++ b ++ c ++ d = a' ++ b' ++ c' ++ d' ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have x0 : ∀ a b c d : BitVec 8, (a ++ b ++ c ++ d).extractLsb 7 0 = d := by
    intros; ext i hi; simp; grind
  have x1 : ∀ a b c d : BitVec 8, (a ++ b ++ c ++ d).extractLsb 15 8 = c := by
    intros; ext i hi; simp; grind
  have x2 : ∀ a b c d : BitVec 8, (a ++ b ++ c ++ d).extractLsb 23 16 = b := by
    intros; ext i hi; simp; grind
  have x3 : ∀ a b c d : BitVec 8, (a ++ b ++ c ++ d).extractLsb 31 24 = a := by
    intros; ext i hi; simp; grind
  constructor
  · intro h
    have e0 := congrArg (BitVec.extractLsb 7 0) h
    have e1 := congrArg (BitVec.extractLsb 15 8) h
    have e2 := congrArg (BitVec.extractLsb 23 16) h
    have e3 := congrArg (BitVec.extractLsb 31 24) h
    rw [x0, x0] at e0; rw [x1, x1] at e1; rw [x2, x2] at e2; rw [x3, x3] at e3
    exact ⟨e3, e2, e1, e0⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

/-- The two copies of a value of 128 bytes at `p` fit: every byte of the
second is the byte of the first, inverted. -/
def Fits (m : Word → BitVec 8) (p : Word) : Prop :=
  ∀ i, i < 128 → m (p + 128#32 + BitVec.ofNat 32 i) = ~~~m (p + BitVec.ofNat 32 i)

/-- The copies fit exactly if the code's two comparisons find nothing: the
last word, and the 124 bytes before it. -/
theorem fits_iff (t : State) (p : Word) : Fits t.mem p ↔
    t.word (p + 252#32) ^^^ t.word (p + 124#32) = 4294967295#32 ∧
      ∀ i, i < 124 → t.mem (p + 128#32 + BitVec.ofNat 32 i) = ~~~t.mem (p + BitVec.ofNat 32 i) := by
  rw [xor_ones]
  simp only [State.word]
  rw [not_four, four_eq]
  constructor
  · intro h
    have h4 := h 124 (by omega)
    have h5 := h 125 (by omega)
    have h6 := h 126 (by omega)
    have h7 := h 127 (by omega)
    refine ⟨⟨?_, ?_, ?_, ?_⟩, fun i hi => h i (by omega)⟩
    · rw [← show p + 128#32 + BitVec.ofNat 32 127 = p + 252#32 + 3 by bv_omega,
        ← show p + BitVec.ofNat 32 127 = p + 124#32 + 3 by bv_omega]; exact h7
    · rw [← show p + 128#32 + BitVec.ofNat 32 126 = p + 252#32 + 2 by bv_omega,
        ← show p + BitVec.ofNat 32 126 = p + 124#32 + 2 by bv_omega]; exact h6
    · rw [← show p + 128#32 + BitVec.ofNat 32 125 = p + 252#32 + 1 by bv_omega,
        ← show p + BitVec.ofNat 32 125 = p + 124#32 + 1 by bv_omega]; exact h5
    · rw [← show p + 128#32 + BitVec.ofNat 32 124 = p + 252#32 by bv_omega,
        ← show p + BitVec.ofNat 32 124 = p + 124#32 by bv_omega]; exact h4
  · rintro ⟨⟨h7, h6, h5, h4⟩, h⟩ i hi
    by_cases hl : i < 124
    · exact h i hl
    · have : i = 124 ∨ i = 125 ∨ i = 126 ∨ i = 127 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · rw [show p + 128#32 + BitVec.ofNat 32 124 = p + 252#32 by bv_omega,
          show p + BitVec.ofNat 32 124 = p + 124#32 by bv_omega]; exact h4
      · rw [show p + 128#32 + BitVec.ofNat 32 125 = p + 252#32 + 1 by bv_omega,
          show p + BitVec.ofNat 32 125 = p + 124#32 + 1 by bv_omega]; exact h5
      · rw [show p + 128#32 + BitVec.ofNat 32 126 = p + 252#32 + 2 by bv_omega,
          show p + BitVec.ofNat 32 126 = p + 124#32 + 2 by bv_omega]; exact h6
      · rw [show p + 128#32 + BitVec.ofNat 32 127 = p + 252#32 + 3 by bv_omega,
          show p + BitVec.ofNat 32 127 = p + 124#32 + 3 by bv_omega]; exact h7

/-- What the second half leaves: the registers of the frame given back,
and at the address in `s2` a word of one and the value, if the copies
fit, or a word of zero. -/
structure Answer (t u : State) : Prop where
  pc : u.pc = t.word (t.get 2#5 + 268#32) &&& ~~~1#32
  sp : u.get 2#5 = t.get 2#5 + 272#32
  s0 : u.get 8#5 = t.word (t.get 2#5 + 264#32)
  s1 : u.get 9#5 = t.word (t.get 2#5 + 260#32)
  s2 : u.get 18#5 = t.word (t.get 2#5 + 256#32)
  others : ∀ r, kept r → r ≠ 2#5 → r ≠ 8#5 → r ≠ 9#5 → r ≠ 18#5 → u.get r = t.get r
  some : Fits t.mem (t.get 9#5) → u.word (t.get 18#5) = 1#32 ∧ ∀ i, i < 128 →
    u.mem (t.get 18#5 + 4#32 + BitVec.ofNat 32 i) = t.mem (t.get 9#5 + BitVec.ofNat 32 i)
  none : ¬Fits t.mem (t.get 9#5) → u.word (t.get 18#5) = 0#32
  rest : ∀ x, 132 ≤ (x - t.get 18#5).toNat → u.mem x = t.mem x

/-- A word of the frame or a register, read at the end, after the result
has been written. -/
macro "back" : tactic =>
  `(tactic| (have := Apart.after ‹Apart (State.get _ 2#5) 272 _ 132›
             have := Apart.before ‹Apart (State.get _ 2#5) 272 _ 132›
             simp (disch := first | bv_omega | fail) only [State.jump_pc, State.jump_get,
               State.set_get, State.put_get, State.copy_get, State.jump_word, State.set_word,
               State.put_word_ne, State.copy_word_ne, reduceIte, BitVec.reduceEq,
               BitVec.reduceNot]))

/-- A register that is kept and not one of the four of the frame is not
written at all. -/
macro "unwritten" : tactic =>
  `(tactic| (rcases kept_cases _ ‹kept _› with h | h | h | h |
               ⟨n1, _, n5, n6, _, _, n10, n11, n12, n13, n14, n15, n16, n17, _⟩
             · exact absurd h ‹_ ≠ 2#5›
             · exact absurd h ‹_ ≠ 8#5›
             · exact absurd h ‹_ ≠ 9#5›
             · exact absurd h ‹_ ≠ 18#5›
             · simp only [State.jump_get, State.set_get, State.copy_get, State.patch_get,
                 State.put_get, *, reduceIte]))

/-- From the return of the first call to the end. -/
theorem answers (t : State) (hload : Loaded t.mem entry code)
    (hcopy : Loaded t.mem Image.KernelMemcpy.entry Image.KernelMemcpy.code)
    (hcmp : Loaded t.mem Image.KernelMemcmp.entry Image.KernelMemcmp.code)
    (hpc : t.pc = 0x800043de#32) (h8 : t.get 8#5 = t.word (t.get 9#5 + 124#32))
    (himg : ∀ i, i < 124 →
      t.mem (t.get 2#5 + 4#32 + BitVec.ofNat 32 i) = ~~~t.mem (t.get 9#5 + BitVec.ofNat 32 i))
    (hco : Apart entry code.size (t.get 18#5) 132)
    (hpo : Apart Image.KernelMemcpy.entry Image.KernelMemcpy.code.size (t.get 18#5) 132)
    (hfo : Apart (t.get 2#5) 272 (t.get 18#5) 132)
    (hos : Apart (t.get 18#5) 132 (t.get 9#5) 256)
    (hfit : (t.get 18#5).toNat + 132 < 2 ^ 32)
    (hal : (t.get 18#5).toNat % 4 = (t.get 9#5).toNat % 4) :
    Leads t (Answer t) := by
  walk_to 0x800043e6#32
  mstep
  subst_vars
  by_cases hp : t.word (t.get 9#5 + 252#32) ^^^ t.word (t.get 9#5 + 124#32) = 4294967295#32
  swap
  · rw [passed _ _ hp]
    walk
    arrive
    refine ⟨?_, ?_, ?_, ?_, ?_, fun r hr n2 n8 n9 n18 => ?_,
      fun hF => absurd ((fits_iff t _).1 hF).1 hp, fun _ => ?_, fun x hx => ?_⟩
    · back
    · back
    · back
    · back
    · back
    · unwritten
    · simp only [State.jump_word, State.set_word, State.put_word_same]
    · simp (disch := first | bv_omega | fail) only [State.jump_mem, State.set_mem, State.put_mem_ne]
  rw [taken _ _ hp]
  walk_to 0x800066d2#32
  refine Leads.then (KernelMemcmp.memcmp_bytes _ 124 (by is_loaded)
    (by simp only [State.jump_pc]; rfl) (by tidy) (by omega)) ?_
  rintro u ⟨j11, j12, j13, j14, rfl⟩
  tidy
  mstep
  subst_vars
  have hsame : KernelMemcmp.differ t.mem (t.get 9#5 + 128#32) (t.get 2#5 + 4#32) 124 = 0#32 ↔
      ∀ i, i < 124 → t.mem (t.get 9#5 + 128#32 + BitVec.ofNat 32 i) =
        ~~~t.mem (t.get 9#5 + BitVec.ofNat 32 i) := by
    rw [KernelMemcmp.differ_zero]
    exact ⟨fun h i hi => by rw [h i hi, himg i hi], fun h i hi => by rw [h i hi, himg i hi]⟩
  by_cases hd : KernelMemcmp.differ t.mem (t.get 9#5 + 128#32) (t.get 2#5 + 4#32) 124 = 0#32
  swap
  · rw [passed _ _ hd]
    walk
    arrive
    refine ⟨?_, ?_, ?_, ?_, ?_, fun r hr n2 n8 n9 n18 => ?_,
      fun hF => absurd (hsame.2 ((fits_iff t _).1 hF).2) hd, fun _ => ?_, fun x hx => ?_⟩
    · back
    · back
    · back
    · back
    · back
    · unwritten
    · simp only [State.jump_word, State.set_word, State.put_word_same]
    · simp (disch := first | bv_omega | fail) only [State.jump_mem, State.set_mem, State.put_mem_ne]
  rw [taken _ _ hd]
  walk_to 0x800066f2#32
  refine Leads.then (KernelMemcpy.memcpy_bytes _ 128 (by is_loaded)
    (by simp only [State.jump_pc]; rfl) (by tidy) (by tidy; bv_omega)
    (by tidy; exact hpo.of_off (by decide))
    (by tidy; exact (hos.part (k := 128) (by bv_omega) (by omega)).less (by omega) (by omega))
    (by tidy; right; bv_omega)) ?_
  rintro u ⟨j5, j6, j11', j12', j13', j14', j15, j16, j17, rfl⟩
  tidy
  walk
  arrive
  refine ⟨?_, ?_, ?_, ?_, ?_, fun r hr n2 n8 n9 n18 => ?_, fun _ => ⟨?_, fun i hi => ?_⟩,
    fun hn => absurd ((fits_iff t _).2 ⟨hp, hsame.1 hd⟩) hn, fun x hx => ?_⟩
  · back
  · back
  · back
  · back
  · back
  · unwritten
  · simp only [State.jump_word, State.set_word, State.put_word_same]
  · have c : (t.get 18#5 + 4#32 + BitVec.ofNat 32 i - (t.get 18#5 + 4#32)).toNat < 128 := by
      bv_omega
    simp (disch := first | bv_omega | fail) only [State.jump_mem, State.set_mem, State.put_mem_ne,
      State.copy_mem, c, reduceIte]
    congr 1
    bv_omega
  · have c : ¬(x - (t.get 18#5 + 4#32)).toNat < 128 := by bv_omega
    simp (disch := first | bv_omega | fail) only [State.jump_mem, State.set_mem, State.put_mem_ne,
      State.copy_mem, c, reduceIte]

/-! ## The whole function -/

/-- What `get` leaves at the address that `a0` held: a word of one and
the 128 bytes of the value, if its two copies fit; a word of zero if they
do not. Memory is as it was but for the frame of the function, 272 bytes
below the stack pointer, and for the 132 bytes of what it returns. -/
structure Result (s u : State) : Prop where
  pc : u.pc = s.get 1#5 &&& ~~~1#32
  kept : ∀ r, kept r → u.get r = s.get r
  some : Fits s.mem (s.get 11#5) → u.word (s.get 10#5) = 1#32 ∧ ∀ i, i < 128 →
    u.mem (s.get 10#5 + 4#32 + BitVec.ofNat 32 i) = s.mem (s.get 11#5 + BitVec.ofNat 32 i)
  none : ¬Fits s.mem (s.get 11#5) → u.word (s.get 10#5) = 0#32
  rest : ∀ x, 272 ≤ (x - (s.get 2#5 - 272#32)).toNat → 132 ≤ (x - s.get 10#5).toNat →
    u.mem x = s.mem x

/-- **`Twice::get` as bytes.** If the machine is at the first of the 144
bytes, with room for the result at the address in `a0` and a value kept
twice at the address in `a1`, then it comes to the return address with
what `Result` says: the value, if every byte of the second copy is the
byte of the first, inverted; nothing otherwise. Every register that a
function keeps is as it was.

On the way the machine goes through the bytes of `memcpy` twice and
through those of `memcmp` once, and comes back; those parts of the proof
are the theorems about those bytes.

Assumed: the frame, the result and the value lie apart from each other;
the frame and the result lie apart from the code that runs after they are
written; the frame is in the address space and the result ends below its
top; and the result and the value lie alike in a word. -/
theorem get_bytes (s : State) (hload : Loaded s.mem entry code)
    (hcopy : Loaded s.mem Image.KernelMemcpy.entry Image.KernelMemcpy.code)
    (hcmp : Loaded s.mem Image.KernelMemcmp.entry Image.KernelMemcmp.code) (hpc : s.pc = entry)
    (hcf : Apart entry code.size (s.get 2#5 - 272#32) 272)
    (hco : Apart entry code.size (s.get 10#5) 132)
    (hpf : Apart Image.KernelMemcpy.entry Image.KernelMemcpy.code.size (s.get 2#5 - 272#32) 272)
    (hpo : Apart Image.KernelMemcpy.entry Image.KernelMemcpy.code.size (s.get 10#5) 132)
    (hmf : Apart Image.KernelMemcmp.entry Image.KernelMemcmp.code.size (s.get 2#5 - 272#32) 272)
    (hfs : Apart (s.get 2#5 - 272#32) 272 (s.get 11#5) 256)
    (hfo : Apart (s.get 2#5 - 272#32) 272 (s.get 10#5) 132)
    (hos : Apart (s.get 10#5) 132 (s.get 11#5) 256)
    (hsp : 272 ≤ (s.get 2#5).toNat) (hfit : (s.get 10#5).toNat + 132 < 2 ^ 32)
    (hal : (s.get 10#5).toNat % 4 = (s.get 11#5).toNat % 4) :
    Leads s (Result s) := by
  refine Leads.then (mirrors s hload hcopy hpc hcf hpf hfs hsp) fun t ht => ?_
  have hx : ∀ x, (x - s.get 11#5).toNat < 256 → t.mem x = s.mem x := fun x hx =>
    ht.rest x (by have := hfs.after; have := hfs.before; bv_omega)
  have hw : t.word (s.get 11#5 + 124#32) = s.word (s.get 11#5 + 124#32) := by
    simp only [State.word]
    rw [hx _ (by bv_omega), hx _ (by bv_omega), hx _ (by bv_omega), hx _ (by bv_omega)]
  have hfits : Fits t.mem (s.get 11#5) ↔ Fits s.mem (s.get 11#5) := by
    constructor
    · intro h i hi
      have := h i hi
      rwa [hx _ (by bv_omega), hx _ (by bv_omega)] at this
    · intro h i hi
      rw [hx _ (by bv_omega), hx _ (by bv_omega)]
      exact h i hi
  refine Leads.then (answers t (hload.apart ht.rest hcf) (hcopy.apart ht.rest hpf)
    (hcmp.apart ht.rest hmf) ht.pc (by rw [ht.s0, ht.s1, hw])
    (fun i hi => by
      rw [ht.sp, ht.s1, hx (s.get 11#5 + BitVec.ofNat 32 i) (by bv_omega),
        show s.get 2#5 - 272#32 + 4#32 = s.get 2#5 - 268#32 by bv_omega]
      exact ht.image i hi)
    (by rw [ht.s2]; exact hco) (by rw [ht.s2]; exact hpo) (by rw [ht.sp, ht.s2]; exact hfo)
    (by rw [ht.s2, ht.s1]; exact hos) (by rw [ht.s2]; exact hfit) (by rw [ht.s2, ht.s1]; exact hal))
    fun u hu => ?_
  refine Leads.here ⟨?_, fun r hr => ?_, fun hF => ?_, fun hn => ?_, fun x hf ho => ?_⟩
  · rw [hu.pc, ht.sp, show s.get 2#5 - 272#32 + 268#32 = s.get 2#5 - 4#32 by bv_omega, ht.ra]
  · by_cases n2 : r = 2#5
    · subst n2; rw [hu.sp, ht.sp]; bv_omega
    by_cases n8 : r = 8#5
    · subst n8
      rw [hu.s0, ht.sp, show s.get 2#5 - 272#32 + 264#32 = s.get 2#5 - 8#32 by bv_omega, ht.r8]
    by_cases n9 : r = 9#5
    · subst n9
      rw [hu.s1, ht.sp, show s.get 2#5 - 272#32 + 260#32 = s.get 2#5 - 12#32 by bv_omega, ht.r9]
    by_cases n18 : r = 18#5
    · subst n18
      rw [hu.s2, ht.sp, show s.get 2#5 - 272#32 + 256#32 = s.get 2#5 - 16#32 by bv_omega, ht.r18]
    exact (hu.others r hr n2 n8 n9 n18).trans (ht.others r hr n2 n8 n9 n18)
  · obtain ⟨h1, h2⟩ := hu.some (by rw [ht.s1]; exact hfits.2 hF)
    rw [ht.s2] at h1 h2
    refine ⟨h1, fun i hi => ?_⟩
    rw [h2 i hi, ht.s1, hx _ (by bv_omega)]
  · have := hu.none (by rw [ht.s1]; exact fun h => hn (hfits.1 h))
    rwa [ht.s2] at this
  · rw [hu.rest x (by rw [ht.s2]; exact ho), ht.rest x hf]

#print axioms get_bytes

end MC.Proof.KernelGet
