import DeRTOS.Spec.Sha256

/-!
# Proofs of SHA-256

The functions of the core that compute a hash never fail and compute
SHA-256 as the specification states it. And the specification is checked
against the standard where that can be done: it gives the hash that the
standard prints for its first example.
-/

open Aeneas Aeneas.Std Result ControlFlow
open dertos_core

namespace DeRTOS.Proofs.Sha256

open DeRTOS.Spec.Sha256

set_option maxRecDepth 100000 in
-- PROVES: REQ-SHA-001
/-- The specification gives the hash that the standard prints for the three
bytes "abc" (FIPS 180-4, the first example for SHA-256). -/
theorem sha256_abc : Spec.Sha256.sha256 [0x61#8, 0x62#8, 0x63#8] =
    [0xba#8, 0x78#8, 0x16#8, 0xbf#8, 0x8f#8, 0x01#8, 0xcf#8, 0xea#8,
     0x41#8, 0x41#8, 0x40#8, 0xde#8, 0x5d#8, 0xae#8, 0x22#8, 0x23#8,
     0xb0#8, 0x03#8, 0x61#8, 0xa3#8, 0x96#8, 0x17#8, 0x7a#8, 0x9c#8,
     0xb4#8, 0x10#8, 0xff#8, 0x61#8, 0xf2#8, 0x00#8, 0x15#8, 0xad#8] := by
  decide +kernel

/-- The words of an array of the core, as bit vectors. -/
def ws {n : Usize} (words : Array U32 n) : List (BitVec 32) := words.val.map (·.bv)

/-- The bytes of an array of the core, as bit vectors. -/
def bs {n : Usize} (bytes : Array U8 n) : List (BitVec 8) := bytes.val.map (·.bv)

/-- A word of an array that has it. -/
theorem ws_getD {n : Usize} (words : Array U32 n) (i : Nat) (h : i < words.val.length) :
    (ws words).getD i 0 = words.val[i].bv := by
  rw [List.getD_eq_getElem _ _ (by simpa [ws] using h)]
  simp [ws]

/-- A byte of an array that has it. -/
theorem bs_getD {n : Usize} (bytes : Array U8 n) (i : Nat) (h : i < bytes.val.length) :
    (bs bytes).getD i 0 = bytes.val[i].bv := by
  rw [List.getD_eq_getElem _ _ (by simpa [bs] using h)]
  simp [bs]

/-- A rotation of the core is that of the bit vector. -/
@[simp]
theorem rotate_right_bv (x by_ : U32) :
    (core.num.U32.rotate_right x by_).bv = x.bv.rotateRight by_.val := rfl

@[step]
theorem small0_spec (x : U32) : sha256.small0 x ⦃ r => r.bv = small0 x.bv ⦄ := by
  unfold sha256.small0
  step*
  simp_all [small0]

@[step]
theorem small1_spec (x : U32) : sha256.small1 x ⦃ r => r.bv = small1 x.bv ⦄ := by
  unfold sha256.small1
  step*
  simp_all [small1]

@[step]
theorem big0_spec (x : U32) : sha256.big0 x ⦃ r => r.bv = big0 x.bv ⦄ := by
  unfold sha256.big0
  step*
  simp_all [big0]

@[step]
theorem big1_spec (x : U32) : sha256.big1 x ⦃ r => r.bv = big1 x.bv ⦄ := by
  unfold sha256.big1
  step*
  simp_all [big1]

@[step]
theorem choose_spec (x y z : U32) :
    sha256.choose x y z ⦃ r => r.bv = choose x.bv y.bv z.bv ⦄ := by
  unfold sha256.choose
  step*
  simp_all [choose]

@[step]
theorem majority_spec (x y z : U32) :
    sha256.majority x y z ⦃ r => r.bv = majority x.bv y.bv z.bv ⦄ := by
  unfold sha256.majority
  step*
  simp_all [majority]

/-- Four bytes shifted into a word are those bytes one after the other. -/
theorem word_eq (a b c d : BitVec 8) :
    a.setWidth 32 <<< 24 ||| b.setWidth 32 <<< 16 ||| c.setWidth 32 <<< 8 ||| d.setWidth 32
      = a ++ b ++ c ++ d := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append]
  have high (x : BitVec 8) (j : Nat) (h : 8 ≤ j) : x.getLsbD j = false :=
    BitVec.getLsbD_of_ge x j h
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ 24 ≤ i) with h | h | h | h
  · simp [h, show i < 16 by omega, show i < 24 by omega, hi]
  · simp [show ¬i < 8 by omega, show i < 16 by omega, show i < 24 by omega,
      show i - 8 < 8 by omega, show i - 8 < 32 by omega, high d i (by omega), hi]
  · simp [show ¬i < 8 by omega, show ¬i < 16 by omega, show i < 24 by omega,
      show ¬i - 8 < 8 by omega, show i - 8 - 8 = i - 16 by omega, show i - 16 < 8 by omega,
      show i - 16 < 32 by omega, high d i (by omega), high c (i - 8) (by omega), hi]
  · simp [show ¬i < 8 by omega, show ¬i < 16 by omega, show ¬i < 24 by omega,
      show ¬i - 8 < 8 by omega, show ¬i - 8 - 8 < 8 by omega,
      show i - 8 - 8 - 8 = i - 24 by omega, show i - 24 < 32 by omega,
      high d i (by omega), high c (i - 8) (by omega), high b (i - 16) (by omega), hi]

/-- `word` never fails and is a word of the block. -/
@[step]
theorem word_spec (block : Array U8 64#usize) (t : Usize) (h : t.val < 16) :
    sha256.word block t ⦃ r => r.bv = (words (bs block))[t.val]! ⦄ := by
  unfold sha256.word
  step*
  have hlen : 4 * t.val + 3 < block.val.length := by scalar_tac
  simp only [words]
  rw [getElem!_pos _ _ (by simpa using h)]
  simp only [List.getElem_map, List.getElem_range]
  rw [← word_eq, bs_getD _ _ (by omega), bs_getD _ _ (by omega), bs_getD _ _ (by omega),
    bs_getD _ _ (by omega)]
  simp_all

/-- The words of an array with one of them written. -/
theorem ws_set {n : Usize} (words : Array U32 n) (i : Usize) (x : U32) :
    ws (words.set i x) = (ws words).set i.val x.bv := by
  simp [ws, List.map_set]

/-- The bytes of an array with one of them written. -/
theorem bs_set {n : Usize} (bytes : Array U8 n) (i : Usize) (x : U8) :
    bs (bytes.set i x) = (bs bytes).set i.val x.bv := by
  simp [bs, List.map_set]

/-- The part of a list up to and with an element that has just been written. -/
theorem take_set_succ {α : Type} (l : List α) (i : Nat) (x : α) (h : i < l.length) :
    (l.set i x).take (i + 1) = l.take i ++ [x] := by
  rw [List.take_succ_eq_append_getElem (by simpa using h)]
  simp [List.take_set_of_le]

/-- An element of the first part of a list is one of the list. -/
theorem getD_of_take {n : Usize} (words : Array U32 n) (scheduled : List (BitVec 32)) (t i : Nat)
    (h : (ws words).take t = scheduled) (hi : i < t) (ht : t ≤ words.val.length) :
    scheduled.getD i 0 = words.val[i].bv := by
  rw [← h, ← ws_getD words i (by omega)]
  simp [List.getD_eq_getElem?_getD, hi]

/-- The schedule so far, one word longer. -/
def extend (scheduled : List (BitVec 32)) : List (BitVec 32) := scheduled ++ [next scheduled]

theorem length_extend (k : Nat) (scheduled : List (BitVec 32)) :
    (extend^[k] scheduled).length = scheduled.length + k := by
  induction k with
  | zero => simp
  | succ k ih => simp [Function.iterate_succ_apply', extend, ih]; omega

theorem length_words (block : List (BitVec 8)) : (words block).length = 16 := by
  simp [words]

/-- The first loop of `schedule`. Invariant: the first `t` words are those
of the block. -/
theorem schedule_loop0_spec (block : Array U8 64#usize) (scheduled : Array U32 64#usize)
    (t : Usize)
    (h : t.val ≤ 16 ∧ (ws scheduled).take t.val = (words (bs block)).take t.val) :
    sha256.schedule_loop0 block scheduled t
      ⦃ r => r.2.val = 16 ∧ (ws r.1).take 16 = words (bs block) ⦄ := by
  unfold sha256.schedule_loop0
  apply loop.spec_decr_nat (fun p => 16 - p.2.val)
    (fun p => p.2.val ≤ 16 ∧ (ws p.1).take p.2.val = (words (bs block)).take p.2.val) _ _ _ ?_ h
  rintro ⟨scheduled, t⟩ ⟨hle, h⟩
  simp only [sha256.schedule_loop0.body]
  simp only at hle h
  split
  case isFalse =>
    have : t.val = 16 := by scalar_tac
    have hall : (words (bs block)).take 16 = words (bs block) :=
      List.take_of_length_le (by simp [length_words])
    simp_all
  case isTrue =>
    have hlt : t.val < 16 := by scalar_tac
    step as ⟨x, hx⟩
    step as ⟨scheduled1, hscheduled1⟩
    step as ⟨t1, ht1⟩
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    have hlen : t.val < (ws scheduled).length := by simp [ws]; scalar_tac
    rw [ht1, hscheduled1, ws_set, take_set_succ _ _ _ hlen, h,
      List.take_succ_eq_append_getElem (by simpa [length_words] using hlt), hx,
      getElem!_pos _ _ (by simpa [length_words] using hlt)]

/-- The second loop of `schedule`. Invariant: the first `t` words are the
schedule that far. -/
theorem schedule_loop1_spec (block : Array U8 64#usize) (scheduled : Array U32 64#usize)
    (t : Usize)
    (h : 16 ≤ t.val ∧ t.val ≤ 64
      ∧ (ws scheduled).take t.val = extend^[t.val - 16] (words (bs block))) :
    sha256.schedule_loop1 scheduled t ⦃ r => ws r = schedule (bs block) ⦄ := by
  unfold sha256.schedule_loop1
  apply loop.spec_decr_nat (fun p => 64 - p.2.val)
    (fun p => 16 ≤ p.2.val ∧ p.2.val ≤ 64
      ∧ (ws p.1).take p.2.val = extend^[p.2.val - 16] (words (bs block))) _ _ _ ?_ h
  rintro ⟨scheduled, t⟩ ⟨hlow, hhigh, h⟩
  simp only [sha256.schedule_loop1.body]
  simp only at hlow hhigh h
  split
  case isFalse =>
    have ht : t.val = 64 := by scalar_tac
    have hall : (ws scheduled).take 64 = ws scheduled :=
      List.take_of_length_le (by simp [ws])
    rw [ht, hall] at h
    have : ws scheduled = schedule (bs block) := h
    simpa using this
  case isTrue =>
    have hlt : t.val < 64 := by scalar_tac
    have hlen : t.val ≤ scheduled.val.length := by scalar_tac
    step*
    refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
    have hlen' : t.val < (ws scheduled).length := by simp [ws]; scalar_tac
    have hk : t.val + 1 - 16 = (t.val - 16) + 1 := by omega
    have hS : (extend^[t.val - 16] (words (bs block))).length = t.val := by
      rw [length_extend, length_words]; omega
    rw [t1_post, a_post, ws_set, take_set_succ _ _ _ hlen', hk, Function.iterate_succ_apply', h]
    generalize extend^[t.val - 16] (words (bs block)) = S at h hS
    simp only [extend, next, hS]
    rw [getD_of_take scheduled S t.val (t.val - 2) h (by omega) hlen,
      getD_of_take scheduled S t.val (t.val - 7) h (by omega) hlen,
      getD_of_take scheduled S t.val (t.val - 15) h (by omega) hlen,
      getD_of_take scheduled S t.val (t.val - 16) h (by omega) hlen]
    simp_all

/-- `schedule` never fails and gives the schedule of the block. -/
@[step]
theorem schedule_spec (block : Array U8 64#usize) :
    sha256.schedule block ⦃ r => ws r = schedule (bs block) ⦄ := by
  unfold sha256.schedule
  simp only
  have hloop := schedule_loop0_spec block (Array.repeat 64#usize 0#u32) 0#usize (by simp)
  step with hloop as ⟨scheduled, t, ht, hscheduled⟩
  apply schedule_loop1_spec block
  refine ⟨by omega, by omega, ?_⟩
  rw [ht, hscheduled]
  rfl

/-- A list of eight. -/
theorem eight {α : Type} (l : List α) (h : l.length = 8) :
    ∃ a b c d e f g h', l = [a, b, c, d, e, f, g, h'] := by
  match l, h with
  | [a, b, c, d, e, f, g, h'], _ => exact ⟨a, b, c, d, e, f, g, h', rfl⟩

/-- `round` never fails and is one round. -/
@[step]
theorem round_spec (v : Array U32 8#usize) (constant scheduled : U32) :
    sha256.round v constant scheduled
      ⦃ r => ws r = round (ws v) (constant.bv, scheduled.bv) ⦄ := by
  unfold sha256.round
  step*
  obtain ⟨a, b, c, d, e, f, g, h, hv⟩ := eight v.val (by simp)
  simp_all [ws, round]

/-- The words of the rounds are those of the specification. -/
theorem rounds_eq : ws sha256.ROUNDS = rounds := by
  unfold sha256.ROUNDS
  rfl

/-- The loop of `compress`. Invariant: `v` is the state after `t` rounds. -/
theorem compress_loop_spec (scheduled : Array U32 64#usize) (state v : Array U32 8#usize)
    (t : Usize)
    (h : t.val ≤ 64
      ∧ ws v = ((rounds.zip (ws scheduled)).take t.val).foldl round (ws state)) :
    sha256.compress_loop scheduled v t
      ⦃ r => ws r = (rounds.zip (ws scheduled)).foldl round (ws state) ⦄ := by
  unfold sha256.compress_loop
  apply loop.spec_decr_nat (fun p => 64 - p.2.val)
    (fun p => p.2.val ≤ 64
      ∧ ws p.1 = ((rounds.zip (ws scheduled)).take p.2.val).foldl round (ws state)) _ _ _ ?_ h
  rintro ⟨v, t⟩ ⟨hle, h⟩
  simp only [sha256.compress_loop.body]
  simp only at hle h
  have hlen : (rounds.zip (ws scheduled)).length = 64 := by simp [← rounds_eq, ws]
  split
  case isFalse =>
    have ht : t.val = 64 := by scalar_tac
    rw [ht, List.take_of_length_le (by omega)] at h
    simpa using h
  case isTrue =>
    have hlt : t.val < 64 := by scalar_tac
    step as ⟨constant, hconstant⟩
    step as ⟨word, hword⟩
    step as ⟨v1, hv1⟩
    step as ⟨t1, ht1⟩
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    rw [ht1, List.take_succ_eq_append_getElem (by omega), List.foldl_append, ← h, hv1]
    simp [← rounds_eq, ws, hconstant, hword]

/-- `compress` never fails and is what a block makes of the state. -/
@[step]
theorem compress_spec (state : Array U32 8#usize) (block : Array U8 64#usize) :
    sha256.compress state block ⦃ r => ws r = compress (ws state) (bs block) ⦄ := by
  unfold sha256.compress
  step as ⟨scheduled, hscheduled⟩
  have hloop := compress_loop_spec scheduled state state 0#usize (by simp)
  step with hloop as ⟨v, hv⟩
  step*
  simp only [compress, ← hscheduled, ← hv]
  obtain ⟨a, b, c, d, e, f, g, h, hstate⟩ := eight state.val (by simp)
  obtain ⟨a', b', c', d', e', f', g', h', hv'⟩ := eight v.val (by simp)
  simp_all [ws]
  rw [← hv]
  simp

/-- A block that is full stays what it is when a byte follows. -/
theorem block_append (message : List (BitVec 8)) (byte : BitVec 8) (i : Nat)
    (h : i < message.length / 64) :
    ((message ++ [byte]).drop (64 * i)).take 64 = (message.drop (64 * i)).take 64 := by
  have hle : 64 * i + 64 ≤ message.length := by omega
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

/-- A byte that does not fill a block leaves the blocks as they are. -/
theorem blocks_append_of_lt (message : List (BitVec 8)) (byte : BitVec 8)
    (h : message.length % 64 ≠ 63) : blocks (message ++ [byte]) = blocks message := by
  have hdiv : (message.length + 1) / 64 = message.length / 64 := by omega
  simp only [blocks, List.length_append, List.length_singleton, hdiv]
  apply List.map_congr_left
  intro i hi
  exact block_append message byte i (by simpa using hi)

/-- A byte that fills a block adds that block: the bytes since the last
full block, and the byte. -/
theorem blocks_append_of_full (message : List (BitVec 8)) (byte : BitVec 8)
    (h : message.length % 64 = 63) :
    blocks (message ++ [byte])
      = blocks message ++ [message.drop (message.length / 64 * 64) ++ [byte]] := by
  have hdiv : (message.length + 1) / 64 = message.length / 64 + 1 := by omega
  simp only [blocks, List.length_append, List.length_singleton, hdiv, List.range_succ,
    List.map_append, List.map_cons, List.map_nil]
  congr 1
  · apply List.map_congr_left
    intro i hi
    exact block_append message byte i (by simpa using hi)
  · rw [List.drop_append_of_le_length (by omega), Nat.mul_comm,
      List.take_of_length_le (by simp; omega)]

/-- What a hash that is not yet finished has to do with the bytes that it
has taken: it has counted them, its state is what their full blocks have
made of the first one, and it keeps the bytes since the last full block. -/
def Hashes (hash : sha256.Hash) (message : List (BitVec 8)) : Prop :=
  hash.length.val = message.length % 2 ^ 64
  ∧ ws hash.state = (blocks message).foldl compress initial
  ∧ (bs hash.block).take (message.length % 64) = message.drop (message.length / 64 * 64)

-- PROVES: REQ-KRN-001
-- PROVES: REQ-SHA-001
/-- `with` never fails and takes a hash one byte further. -/
theorem with_spec (hash : sha256.Hash) (byte : U8) (message : List (BitVec 8))
    (h : Hashes hash message) :
    sha256.with hash byte ⦃ r => Hashes r (message ++ [byte.bv]) ⦄ := by
  obtain ⟨hlength, hstate, hblock⟩ := h
  unfold sha256.with
  step as ⟨i, hi⟩
  step as ⟨place, hplace⟩
  have hat : place.val = message.length % 64 := by
    rw [hplace, UScalar.cast_val_eq]
    cases System.Platform.numBits_eq <;> simp [*] <;> omega
  step as ⟨old, put, _, hput⟩
  have hlen : (bs hash.block).length = 64 := by simp [bs]
  have hlength1 : ∀ length1 : U64, length1 = core.num.U64.wrapping_add hash.length 1#u64 →
      length1.val = (message ++ [byte.bv]).length % 2 ^ 64 := by
    intro length1 h
    simp [h, hlength]
    scalar_tac
  by_cases hfull : place = 63#usize
  · simp only [hfull, ite_true]
    step as ⟨state1, hstate1⟩
    step as ⟨length1, hlength1'⟩
    have h63 : place.val = 63 := by simp [hfull]
    have hmod : message.length % 64 = 63 := by omega
    refine ⟨hlength1 _ hlength1', ?_, ?_⟩
    · simp only
      rw [hstate1, hstate, blocks_append_of_full _ _ hmod, List.foldl_append, hput, bs_set]
      simp only [List.foldl_cons, List.foldl_nil]
      congr 1
      rw [← hblock, hmod, hfull,
        ← take_set_succ _ _ _ (by omega : 63 < (bs hash.block).length)]
      exact (List.take_of_length_le (by simp [hlen])).symm
    · have h0 : (message.length + 1) % 64 = 0 := by omega
      have hall : (message.length + 1) / 64 * 64 = message.length + 1 := by omega
      simp [h0, hall]
  · simp only [hfull, ite_false]
    step as ⟨length1, hlength1'⟩
    have h63 : place.val ≠ 63 := by
      intro h
      exact hfull (by scalar_tac)
    have hmod : message.length % 64 ≠ 63 := by omega
    refine ⟨hlength1 _ hlength1', ?_, ?_⟩
    · simp only
      rw [blocks_append_of_lt _ _ hmod, hstate]
    · have h1 : (message.length + 1) % 64 = message.length % 64 + 1 := by omega
      have hdiv : (message.length + 1) / 64 = message.length / 64 := by omega
      simp only [List.length_append, List.length_singleton, h1, hdiv]
      rw [hput, bs_set, hat, take_set_succ _ _ _ (by omega), hblock,
        List.drop_append_of_le_length (by omega)]

/-- The first loop of `finish`. Invariant: the hash has taken the message,
the one bit, and some of the zero bytes that follow, never too many. -/
theorem finish_loop0_spec (padded : sha256.Hash) (message : List (BitVec 8))
    (h : ∃ zeros, Hashes padded (message ++ 0x80#8 :: List.replicate zeros 0#8)
      ∧ zeros ≤ (119 - message.length % 64) % 64) :
    sha256.finish_loop0 padded
      ⦃ r => Hashes ⟨r.1, r.2.1, r.2.2⟩
        (message ++ 0x80#8 :: List.replicate ((119 - message.length % 64) % 64) 0#8) ⦄ := by
  unfold sha256.finish_loop0
  apply loop.spec_decr_nat (fun p => (120 - p.length.val % 64) % 64)
    (fun p => ∃ zeros, Hashes p (message ++ 0x80#8 :: List.replicate zeros 0#8)
      ∧ zeros ≤ (119 - message.length % 64) % 64) _ _ _ ?_ h
  rintro padded ⟨zeros, h, hle⟩
  simp only [sha256.finish_loop0.body]
  have hlength := h.1
  simp only [List.length_append, List.length_cons, List.length_replicate] at hlength
  step as ⟨i, hi⟩
  split
  case isFalse hdone =>
    have h56 : i.val = 56 := by
      simp at hdone
      simp [hdone]
    have hzeros : zeros = (119 - message.length % 64) % 64 := by omega
    rw [← hzeros]
    simpa using h
  case isTrue hmore =>
    have hne : i.val ≠ 56 := by
      intro h56
      simp at hmore
      exact hmore (by scalar_tac)
    step with with_spec padded 0#u8 _ h as ⟨padded1, hpadded1⟩
    have hlength1 := hpadded1.1
    simp only [List.length_append, List.length_cons, List.length_replicate,
      List.length_nil] at hlength1
    have hlist : (message ++ 0x80#8 :: List.replicate zeros 0#8) ++ [0#8]
        = message ++ 0x80#8 :: List.replicate (zeros + 1) 0#8 := by
      simp [List.replicate_succ']
    have hpadded1 : Hashes padded1 (message ++ 0x80#8 :: List.replicate (zeros + 1) 0#8) := by
      rw [← hlist]
      exact hpadded1
    exact ⟨⟨zeros + 1, hpadded1, by omega⟩, by omega⟩

/-- The eight bytes of a number of 64 bits, the most significant first. -/
def eightBytes (bits : BitVec 64) : List (BitVec 8) :=
  (List.range 8).map fun i => (bits >>> (56 - 8 * i)).setWidth 8

/-- The second loop of `finish`. Invariant: the hash has taken some bytes
and the first `i` bytes of the number of bits. -/
theorem finish_loop1_spec (bits : U64) (padded : sha256.Hash) (i : I32)
    (message : List (BitVec 8))
    (h : 0 ≤ i.val ∧ i.val ≤ 8
      ∧ Hashes padded (message ++ (eightBytes bits.bv).take i.toNat)) :
    sha256.finish_loop1 bits padded i
      ⦃ r => Hashes r (message ++ eightBytes bits.bv) ⦄ := by
  unfold sha256.finish_loop1
  apply loop.spec_decr_nat (fun p => 8 - p.2.toNat)
    (fun p => 0 ≤ p.2.val ∧ p.2.val ≤ 8
      ∧ Hashes p.1 (message ++ (eightBytes bits.bv).take p.2.toNat)) _ _ _ ?_ h
  rintro ⟨padded, i⟩ ⟨hlow, hhigh, h⟩
  simp only [sha256.finish_loop1.body]
  simp only at hlow hhigh h
  have hlen : (eightBytes bits.bv).length = 8 := by simp [eightBytes]
  split
  case isFalse =>
    have hi : i.toNat = 8 := by scalar_tac
    rw [hi, List.take_of_length_le (by omega)] at h
    simpa using h
  case isTrue =>
    have hlt : i.toNat < 8 := by scalar_tac
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have hshift : (i2.val).toNat = 56 - 8 * i.toNat := by scalar_tac
    have hbyte : i4.bv = (eightBytes bits.bv)[i.toNat]'(by omega) := by
      simp only [eightBytes, List.getElem_map, List.getElem_range, ← hshift]
      simp [*]
    step with with_spec padded i4 _ h as ⟨padded1, hpadded1⟩
    step as ⟨i5, hi5⟩
    refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
    have hnext : i5.toNat = i.toNat + 1 := by scalar_tac
    rw [hnext, List.take_succ_eq_append_getElem (by omega), ← List.append_assoc, ← hbyte]
    exact hpadded1

/-- The third loop of `finish`. Invariant: the first `i` bytes are those of
the state. -/
theorem finish_loop2_spec (padded : sha256.Hash) (hash : Array U8 32#usize) (i : Usize)
    (h : i.val ≤ 32 ∧ (bs hash).take i.val = (bytes (ws padded.state)).take i.val) :
    sha256.finish_loop2 padded hash i ⦃ r => bs r = bytes (ws padded.state) ⦄ := by
  unfold sha256.finish_loop2
  apply loop.spec_decr_nat (fun p => 32 - p.2.val)
    (fun p => p.2.val ≤ 32
      ∧ (bs p.1).take p.2.val = (bytes (ws padded.state)).take p.2.val) _ _ _ ?_ h
  rintro ⟨hash, i⟩ ⟨hle, h⟩
  simp only [sha256.finish_loop2.body]
  simp only at hle h
  have hlen : (bytes (ws padded.state)).length = 32 := by simp [bytes]
  split
  case isFalse =>
    have hi : i.val = 32 := by scalar_tac
    have hlen' : (bs hash).length = 32 := by simp [bs]
    rw [hi, List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at h
    simpa using h
  case isTrue =>
    have hlt : i.val < 32 := by scalar_tac
    step*
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    have hlen' : i.val < (bs hash).length := by simp [bs]; scalar_tac
    have hword : i.val / 4 < padded.state.val.length := by scalar_tac
    rw [i8_post, a_post, bs_set, take_set_succ _ _ _ hlen', h,
      List.take_succ_eq_append_getElem (by omega)]
    congr 2
    simp only [bytes, List.getElem_map, List.getElem_range]
    rw [ws_getD _ _ hword]
    simp [*]

/-- Eight times a number of 64 bits. -/
theorem shift_three (length : U64) (count : Nat) (h : length.val = count % 2 ^ 64) :
    length.bv <<< 3 = BitVec.ofNat 64 (8 * count) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, h]
  omega

-- PROVES: REQ-KRN-001
-- PROVES: REQ-SHA-001
/-- `finish` never fails and gives SHA-256 of the bytes that a hash has
taken. -/
theorem finish_spec (hash : sha256.Hash) (message : List (BitVec 8))
    (h : Hashes hash message) :
    sha256.finish hash ⦃ r => bs r = Spec.Sha256.sha256 message ⦄ := by
  unfold sha256.finish
  step as ⟨bits, _, hbits⟩
  rw [shift_three _ _ h.1] at hbits
  step with with_spec hash 128#u8 _ h as ⟨padded, hpadded⟩
  have hloop0 := finish_loop0_spec padded message ⟨0, by simpa using hpadded, by omega⟩
  step with hloop0 as ⟨state, block, length, hzeros⟩
  have hloop1 := finish_loop1_spec bits ⟨state, block, length⟩ 0#i32 _
    ⟨by simp, by simp, by simpa using hzeros⟩
  step with hloop1 as ⟨padded1, hpadded1⟩
  have hpadding : message ++ 0x80#8 :: List.replicate ((119 - message.length % 64) % 64) 0#8
      ++ eightBytes bits.bv = message ++ padding message.length := by
    simp [padding, eightBytes, hbits]
  rw [hpadding] at hpadded1
  rw [Spec.Sha256.sha256, ← hpadded1.2.1]
  exact finish_loop2_spec padded1 (Array.repeat 32#usize 0#u8) 0#usize (by simp)

/-- The bytes of a slice, as bit vectors. -/
def input (memory : Slice U8) : List (BitVec 8) := memory.val.map (·.bv)

-- PROVES: REQ-SHA-001
/-- The hash of no bytes has taken none. With `with_spec` this makes every
hash that the core can make one that `Hashes` holds of: the fields of a
hash are private, so `NONE` and `with` are the only ways to one. -/
theorem none_spec : Hashes sha256.NONE [] := by
  unfold sha256.NONE
  refine ⟨by simp, ?_, by simp⟩
  unfold sha256.INITIAL
  rfl

/-- The loop of `sha256`. Invariant: the hash has taken the first `i`
bytes. -/
theorem sha256_loop_spec (memory : Slice U8) (hash : sha256.Hash) (i : Usize)
    (h : i.val ≤ memory.length ∧ Hashes hash ((input memory).take i.val)) :
    sha256.sha256_loop memory hash i ⦃ r => Hashes r (input memory) ⦄ := by
  unfold sha256.sha256_loop
  apply loop.spec_decr_nat (fun p => memory.length - p.2.val)
    (fun p => p.2.val ≤ memory.length ∧ Hashes p.1 ((input memory).take p.2.val)) _ _ _ ?_ h
  rintro ⟨hash, i⟩ ⟨hle, h⟩
  simp only [sha256.sha256_loop.body]
  simp only at hle h
  split
  case isFalse =>
    have : (input memory).take i.val = input memory :=
      List.take_of_length_le (by simp [input]; scalar_tac)
    simp_all
  case isTrue =>
    have hlt : i.val < memory.length := by scalar_tac
    step as ⟨byte, hbyte⟩
    step with with_spec hash byte _ h as ⟨hash1, hhash1⟩
    step as ⟨i1, hi1⟩
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    have hlen : i.val < (input memory).length := by simpa [input] using hlt
    rw [hi1, List.take_succ_eq_append_getElem hlen]
    simpa [input, hbyte] using hhash1

-- PROVES: REQ-KRN-001
-- PROVES: REQ-SHA-001
/-- `sha256` never fails and returns SHA-256 of the bytes. -/
@[step]
theorem sha256_spec (memory : Slice U8) :
    sha256.sha256 memory ⦃ r => bs r = Spec.Sha256.sha256 (input memory) ⦄ := by
  unfold sha256.sha256
  have hloop := sha256_loop_spec memory sha256.NONE 0#usize
    ⟨by simp, by simpa using none_spec⟩
  step with hloop as ⟨hash, hhash⟩
  exact finish_spec hash _ hhash

end DeRTOS.Proofs.Sha256
