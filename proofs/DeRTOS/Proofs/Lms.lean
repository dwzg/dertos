import DeRTOS.Spec.Lms
import DeRTOS.Proofs.Sha256

/-!
# Proofs of the check of an LMS signature

`verify` never fails, whatever bytes it is given as a key, a message and a
signature, and it says what the specification says: whether the signature
is valid as RFC 8554 defines it.
-/

open Aeneas Aeneas.Std Result ControlFlow
open dertos_core

namespace DeRTOS.Proofs.Lms

open DeRTOS.Spec.Lms
open DeRTOS.Proofs.Sha256 (Hashes bs input with_spec finish_spec)

@[simp] theorem KEY_eq : lms.KEY = 56#usize := by unfold lms.KEY; rfl
@[simp] theorem ONE_TIME_eq : lms.ONE_TIME = 3#u32 := by unfold lms.ONE_TIME; rfl
@[simp] theorem CHAINS_eq : lms.CHAINS = 67#usize := by unfold lms.CHAINS; rfl
@[simp] theorem LAST_eq : lms.LAST = 15#u8 := by unfold lms.LAST; rfl
@[simp] theorem RANDOM_eq : lms.RANDOM = 8#usize := by unfold lms.RANDOM; rfl
@[simp] theorem VALUES_eq : lms.VALUES = 40#usize := by unfold lms.VALUES; rfl
@[simp] theorem TREE_eq : lms.TREE = 2184#usize := by unfold lms.TREE; rfl
@[simp] theorem PATH_eq : lms.PATH = 2188#usize := by unfold lms.PATH; rfl
@[simp] theorem OF_ENDS_eq : lms.OF_ENDS = 32896#u16 := by unfold lms.OF_ENDS; rfl
@[simp] theorem OF_MESSAGE_eq : lms.OF_MESSAGE = 33153#u16 := by unfold lms.OF_MESSAGE; rfl
@[simp] theorem OF_LEAF_eq : lms.OF_LEAF = 33410#u16 := by unfold lms.OF_LEAF; rfl
@[simp] theorem OF_NODES_eq : lms.OF_NODES = 33667#u16 := by unfold lms.OF_NODES; rfl

/-- Some bytes from a place, and one more. -/
theorem slice_succ (bytes : Bytes) (start k : Nat) (h : start + k < bytes.length) :
    slice bytes start (k + 1) = slice bytes start k ++ [bytes[start + k]] := by
  simp only [slice]
  rw [List.take_succ_eq_append_getElem (by simp; omega)]
  simp

/-- A byte of the core is the byte of a number that it has the value of. -/
theorem byte_eq (x : U8) (k : Nat) (h : x.val = k % 256) : x.bv = BitVec.ofNat 8 k := by
  apply BitVec.eq_of_toNat_eq
  simp [h]

/-- The loop of `with_bytes`. Invariant: the hash has taken the bytes from
`start` up to `i`. -/
theorem with_bytes_loop_spec (bytes : Slice U8) (start stop : Usize)
    (first : List (BitVec 8)) (hash : sha256.Hash) (i : Usize)
    (hstop : stop.val ≤ bytes.length)
    (h : start.val ≤ i.val ∧ i.val ≤ stop.val
      ∧ Hashes hash (first ++ slice (input bytes) start.val (i.val - start.val))) :
    lms.with_bytes_loop bytes stop hash i
      ⦃ r => Hashes r (first ++ slice (input bytes) start.val (stop.val - start.val)) ⦄ := by
  unfold lms.with_bytes_loop
  apply loop.spec_decr_nat (fun p => stop.val - p.2.val)
    (fun p => start.val ≤ p.2.val ∧ p.2.val ≤ stop.val
      ∧ Hashes p.1 (first ++ slice (input bytes) start.val (p.2.val - start.val))) _ _ _ ?_ h
  rintro ⟨hash, i⟩ ⟨hlow, hhigh, h⟩
  simp only [lms.with_bytes_loop.body]
  simp only at hlow hhigh h
  split
  case isFalse =>
    have : i.val = stop.val := by scalar_tac
    simp_all
  case isTrue =>
    have hlt : i.val < stop.val := by scalar_tac
    step as ⟨byte, hbyte⟩
    step with with_spec hash byte _ h as ⟨hash1, hhash1⟩
    step as ⟨i1, hi1⟩
    refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
    have hk : i1.val - start.val = (i.val - start.val) + 1 := by scalar_tac
    have hat : start.val + (i.val - start.val) = i.val := by omega
    have hlen : i.val < (input bytes).length := by simp [input]; scalar_tac
    rw [hk, slice_succ _ _ _ (by omega), ← List.append_assoc]
    simpa [hat, input, hbyte] using hhash1

/-- `with_bytes` never fails and takes a hash further by some bytes of a
slice. -/
theorem with_bytes_spec (hash : sha256.Hash) (bytes : Slice U8) (start stop : Usize)
    (first : List (BitVec 8)) (h : Hashes hash first)
    (hle : start.val ≤ stop.val ∧ stop.val ≤ bytes.length) :
    lms.with_bytes hash bytes start stop
      ⦃ r => Hashes r (first ++ slice (input bytes) start.val (stop.val - start.val)) ⦄ := by
  unfold lms.with_bytes
  exact with_bytes_loop_spec bytes start stop first hash start hle.2
    ⟨le_refl _, hle.1, by simpa [slice] using h⟩

/-- The loop of `with_value`. Invariant: the hash has taken the first `i`
bytes of the value. -/
theorem with_value_loop_spec (value : Array U8 32#usize) (first : List (BitVec 8))
    (hash : sha256.Hash) (i : Usize)
    (h : i.val ≤ 32 ∧ Hashes hash (first ++ (bs value).take i.val)) :
    lms.with_value_loop value hash i ⦃ r => Hashes r (first ++ bs value) ⦄ := by
  unfold lms.with_value_loop
  apply loop.spec_decr_nat (fun p => 32 - p.2.val)
    (fun p => p.2.val ≤ 32 ∧ Hashes p.1 (first ++ (bs value).take p.2.val)) _ _ _ ?_ h
  rintro ⟨hash, i⟩ ⟨hle, h⟩
  simp only [lms.with_value_loop.body]
  simp only at hle h
  have hlen : (bs value).length = 32 := by simp [bs]
  split
  case isFalse =>
    have hi : i.val = 32 := by scalar_tac
    rw [hi, List.take_of_length_le (by omega)] at h
    simpa using h
  case isTrue =>
    have hlt : i.val < 32 := by scalar_tac
    step as ⟨byte, hbyte⟩
    step with with_spec hash byte _ h as ⟨hash1, hhash1⟩
    step as ⟨i1, hi1⟩
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    rw [hi1, List.take_succ_eq_append_getElem (by omega), ← List.append_assoc]
    simpa [bs, hbyte] using hhash1

/-- `with_value` never fails and takes a hash further by 32 bytes. -/
theorem with_value_spec (hash : sha256.Hash) (value : Array U8 32#usize)
    (first : List (BitVec 8)) (h : Hashes hash first) :
    lms.with_value hash value ⦃ r => Hashes r (first ++ bs value) ⦄ := by
  unfold lms.with_value
  exact with_value_loop_spec value first hash 0#usize ⟨by simp, by simpa using h⟩

/-- `with_two` never fails and takes a hash further by a number of two
bytes. -/
theorem with_two_spec (hash : sha256.Hash) (number : U16) (first : List (BitVec 8))
    (h : Hashes hash first) :
    lms.with_two hash number ⦃ r => Hashes r (first ++ u16str number.val) ⦄ := by
  unfold lms.with_two
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step with with_spec hash i1 _ h as ⟨hash1, hhash1⟩
  step as ⟨i2, hi2⟩
  step with with_spec hash1 i2 _ hhash1 as ⟨hash2, hhash2⟩
  have h1 : i1.bv = BitVec.ofNat 8 (number.val / 2 ^ 8) := by
    apply byte_eq
    simp [hi1, UScalar.cast_val_eq, hi, Nat.shiftRight_eq_div_pow]
  have h2 : i2.bv = BitVec.ofNat 8 number.val := by
    apply byte_eq
    simp [hi2, UScalar.cast_val_eq]
  simpa [u16str, h1, h2] using hhash2

/-- `with_four` never fails and takes a hash further by a number of four
bytes. -/
theorem with_four_spec (hash : sha256.Hash) (number : U32) (first : List (BitVec 8))
    (h : Hashes hash first) :
    lms.with_four hash number ⦃ r => Hashes r (first ++ u32str number.val) ⦄ := by
  unfold lms.with_four
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step with with_two_spec hash i1 _ h as ⟨hash1, hhash1⟩
  step as ⟨i2, hi2⟩
  step with with_two_spec hash1 i2 _ hhash1 as ⟨hash2, hhash2⟩
  have h1 : i1.val = number.val / 2 ^ 16 := by
    simp [hi1, UScalar.cast_val_eq, hi, Nat.shiftRight_eq_div_pow]
    scalar_tac
  have h2 : i2.val = number.val % 2 ^ 16 := by
    simp [hi2, UScalar.cast_val_eq]
  have e1 : BitVec.ofNat 8 (number.val / 2 ^ 16 / 2 ^ 8) = BitVec.ofNat 8 (number.val / 2 ^ 24) := by
    rw [Nat.div_div_eq_div_mul]; rfl
  have e2 : BitVec.ofNat 8 (number.val % 2 ^ 16 / 2 ^ 8) = BitVec.ofNat 8 (number.val / 2 ^ 8) := by
    apply BitVec.eq_of_toNat_eq
    simp
    omega
  have e3 : BitVec.ofNat 8 (number.val % 2 ^ 16) = BitVec.ofNat 8 number.val := by
    apply BitVec.eq_of_toNat_eq
    simp
  simp only [u16str, h1, h2, e1, e2, e3, List.append_assoc] at hhash2
  simpa [u32str] using hhash2

/-- The loop of `value_at`. Invariant: the first `i` bytes are those of the
slice from `place`. -/
theorem value_at_loop_spec (bytes : Slice U8) (place : Usize) (value : Array U8 32#usize)
    (i : Usize) (hfits : place.val + 32 ≤ bytes.length)
    (h : i.val ≤ 32 ∧ (bs value).take i.val = slice (input bytes) place.val i.val) :
    lms.value_at_loop bytes place value i
      ⦃ r => bs r = slice (input bytes) place.val 32 ⦄ := by
  unfold lms.value_at_loop
  apply loop.spec_decr_nat (fun p => 32 - p.2.val)
    (fun p => p.2.val ≤ 32 ∧ (bs p.1).take p.2.val = slice (input bytes) place.val p.2.val)
    _ _ _ ?_ h
  rintro ⟨value, i⟩ ⟨hle, h⟩
  simp only [lms.value_at_loop.body]
  simp only at hle h
  have hlen : (bs value).length = 32 := by simp [bs]
  split
  case isFalse =>
    have hi : i.val = 32 := by scalar_tac
    rw [hi, List.take_of_length_le (by omega)] at h
    simpa using h
  case isTrue =>
    have hlt : i.val < 32 := by scalar_tac
    step as ⟨i1, hi1⟩
    step as ⟨byte, hbyte⟩
    step as ⟨value1, hvalue1⟩
    step as ⟨i3, hi3⟩
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    have hin : place.val + i.val < (input bytes).length := by simp [input]; scalar_tac
    rw [hi3, slice_succ _ _ _ hin, ← h]
    have hset : bs value1 = (bs value).set i.val byte.bv := by simp [bs, hvalue1]
    rw [hset, List.take_succ_eq_append_getElem (by simp; omega)]
    simp [List.take_set_of_le, input, hbyte, hi1]

/-- `value_at` never fails and gives 32 bytes of a slice. -/
theorem value_at_spec (bytes : Slice U8) (place : Usize)
    (hfits : place.val + 32 ≤ bytes.length) :
    lms.value_at bytes place ⦃ r => bs r = slice (input bytes) place.val 32 ⦄ := by
  unfold lms.value_at
  exact value_at_loop_spec bytes place _ 0#usize hfits ⟨by simp, by simp [slice]⟩

/-- The number that four bytes are. -/
theorem strTou32_eq (bytes : Bytes) (h : 4 ≤ bytes.length) :
    strTou32 bytes = 2 ^ 24 * (bytes.getD 0 0).toNat + 2 ^ 16 * (bytes.getD 1 0).toNat
      + 2 ^ 8 * (bytes.getD 2 0).toNat + (bytes.getD 3 0).toNat := by
  match bytes, h with
  | a :: b :: c :: d :: rest, _ =>
    simp [strTou32]
    omega

/-- Four bytes one after the other, as a number. -/
theorem toNat_four (a b c d : BitVec 8) :
    (a ++ b ++ c ++ d).toNat = 2 ^ 24 * a.toNat + 2 ^ 16 * b.toNat + 2 ^ 8 * c.toNat + d.toNat := by
  simp only [BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt b.isLt, ← Nat.shiftLeft_add_eq_or_of_lt c.isLt,
    ← Nat.shiftLeft_add_eq_or_of_lt d.isLt]
  simp only [Nat.shiftLeft_eq]
  omega

/-- A byte of the rest of a slice. -/
theorem getD_drop_input (bytes : Slice U8) (place k : Nat) (h : place + k < bytes.length) :
    ((input bytes).drop place).getD k 0 = (bytes.val[place + k]'(by scalar_tac)).bv := by
  have : place + k < bytes.val.length := by scalar_tac
  simp [input, List.getD_eq_getElem?_getD, List.getElem?_drop, this]

/-- `number` never fails on four bytes that the slice has, and gives the
number that they are. -/
theorem number_spec (bytes : Slice U8) (place : Usize)
    (hfits : place.val + 4 ≤ bytes.length) :
    lms.number bytes place ⦃ r => r.val = strTou32 ((input bytes).drop place.val) ⦄ := by
  unfold lms.number
  step*
  have hbv : (i12 ||| i15).bv = i.bv ++ i4.bv ++ i9.bv ++ i14.bv := by
    rw [← Sha256.word_eq]
    simp_all
  have hval : (i12 ||| i15).val = (i.bv ++ i4.bv ++ i9.bv ++ i14.bv).toNat := by
    rw [← hbv]
    rfl
  rw [hval, toNat_four, strTou32_eq _ (by simp [input]; scalar_tac),
    getD_drop_input _ _ 0 (by scalar_tac), getD_drop_input _ _ 1 (by scalar_tac),
    getD_drop_input _ _ 2 (by scalar_tac), getD_drop_input _ _ 3 (by scalar_tac)]
  simp_all

/-- A digit of four bits is at most fifteen. -/
theorem coef_le (S : Bytes) (i : Nat) : coef S i 4 ≤ 15 := by
  simp only [coef]
  exact Nat.and_le_left

/-- Digit `i` of four bits: the upper or the lower half of byte `i / 2`. -/
theorem coef_four (S : Bytes) (i : Nat) :
    coef S i 4 = if i % 2 = 1 then (S.getD (i / 2) 0).toNat % 16
      else (S.getD (i / 2) 0).toNat / 16 := by
  have hbyte : (S.getD (i / 2) 0).toNat < 256 := (S.getD (i / 2) 0).isLt
  have hindex : i * 4 / 8 = i / 2 := by omega
  simp only [coef, hindex]
  rw [Nat.and_comm, show 2 ^ 4 - 1 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  split
  case isTrue h =>
    have : 8 - (4 * (i % (8 / 4)) + 4) = 0 := by omega
    simp [this]
  case isFalse h =>
    have : 8 - (4 * (i % (8 / 4)) + 4) = 4 := by omega
    rw [this, Nat.shiftRight_eq_div_pow]
    omega

/-- `digit` never fails and gives a digit of the hash. -/
theorem digit_spec (hashed : Array U8 32#usize) (i : Usize) (h : i.val < 64) :
    lms.digit hashed i ⦃ r => r.val = coef (bs hashed) i.val 4 ⦄ := by
  unfold lms.digit
  step as ⟨i1, hi1⟩
  step as ⟨byte, hbyte⟩
  step as ⟨i2, hi2⟩
  have hget : ((bs hashed).getD (i.val / 2) 0).toNat = byte.val := by
    rw [Sha256.bs_getD _ _ (by scalar_tac)]
    simp [hbyte, hi1]
  rw [coef_four, hget]
  split
  case isTrue hodd =>
    have : i.val % 2 = 1 := by scalar_tac
    simp only [this, ite_true]
    have hand : (byte &&& 15#u8).val = byte.val % 16 := by
      simp only [UScalar.val_and]
      exact Nat.and_two_pow_sub_one_eq_mod byte.val 4
    simp [hand]
  case isFalse hodd =>
    have : ¬ i.val % 2 = 1 := by scalar_tac
    simp only [this, ite_false]
    step as ⟨r, hr⟩
    rw [hr, Nat.shiftRight_eq_div_pow]

/-- What the digits up to `i` lack of fifteen, added up. -/
def lacking (S : Bytes) (i : Nat) : Nat := ((List.range i).map fun i => 2 ^ w - 1 - coef S i w).sum

theorem lacking_succ (S : Bytes) (i : Nat) :
    lacking S (i + 1) = lacking S i + (15 - coef S i 4) := by
  simp [lacking, List.range_succ, w]

theorem lacking_le (S : Bytes) (i : Nat) : lacking S i ≤ 15 * i := by
  induction i with
  | zero => simp [lacking]
  | succ i ih => rw [lacking_succ]; omega

/-- The loop of `checksum`. Invariant: the sum is of the digits up to `i`. -/
theorem checksum_loop_spec (hashed : Array U8 32#usize) (sum : U16) (i : Usize)
    (h : i.val ≤ 64 ∧ sum.val = lacking (bs hashed) i.val) :
    lms.checksum_loop hashed sum i ⦃ r => r.val = lacking (bs hashed) 64 ⦄ := by
  unfold lms.checksum_loop
  apply loop.spec_decr_nat (fun p => 64 - p.2.val)
    (fun p => p.2.val ≤ 64 ∧ p.1.val = lacking (bs hashed) p.2.val) _ _ _ ?_ h
  rintro ⟨sum, i⟩ ⟨hle, h⟩
  simp only [lms.checksum_loop.body]
  simp only at hle h
  split
  case isFalse =>
    have hi : i.val = 64 := by scalar_tac
    simpa [hi] using h
  case isTrue =>
    have hlt : i.val < 64 := by scalar_tac
    have hmost := lacking_le (bs hashed) i.val
    step with digit_spec hashed i hlt as ⟨d, hd⟩
    have hd15 := coef_le (bs hashed) i.val
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨sum1, hsum1⟩
    step as ⟨i4, hi4⟩
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    rw [hi4, lacking_succ, hsum1, h, hi3]
    simp [UScalar.cast_val_eq, hi2, hd]
    omega

/-- `checksum` never fails and gives the checksum of the hash. -/
theorem checksum_spec (hashed : Array U8 32#usize) :
    lms.checksum hashed ⦃ r => r.val = cksm (bs hashed) ⦄ := by
  unfold lms.checksum
  step with checksum_loop_spec hashed 0#u16 0#usize ⟨by simp, by simp [lacking]⟩ as ⟨sum, hsum⟩
  step as ⟨r, hr⟩
  have hsize : U16.size = 2 ^ 16 := by scalar_tac
  rw [hr, hsum, hsize]
  simp [cksm, lacking, n, w, ls]

/-- `step` never fails and gives a digit of the hash and its checksum. -/
theorem step_spec (hashed : Array U8 32#usize) (sum : U16) (i : Usize) (h : i.val < 67) :
    lms.step hashed sum i ⦃ r => r.val = coef (bs hashed ++ u16str sum.val) i.val 4 ⦄ := by
  unfold lms.step
  have hlen : (bs hashed).length = 32 := by simp [bs]
  split
  case isTrue hlt =>
    have hlt' : i.val < 64 := by scalar_tac
    step with digit_spec hashed i hlt' as ⟨d, hd⟩
    rw [hd, coef_four, coef_four, List.getD_append _ _ _ _ (by omega)]
  case isFalse hge =>
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    have hsum : sum.val < 65536 := by scalar_tac
    have hcast : (UScalar.cast UScalarTy.U8 i5).val = (sum.val >>> i3.val) % 16 := by
      have h15 : (i4 &&& 15#u16).val = i4.val % 2 ^ 4 := by
        simp only [UScalar.val_and]
        exact Nat.and_two_pow_sub_one_eq_mod i4.val 4
      simp only [UScalar.cast_val_eq, hi5, h15, hi4]
      simp
      omega
    rw [hcast, coef_four]
    rcases (by scalar_tac : i.val = 64 ∨ i.val = 65 ∨ i.val = 66) with hi | hi | hi
    · have h3 : i3.val = 12 := by scalar_tac
      rw [hi, h3, List.getD_append_right _ _ _ _ (by omega), hlen]
      simp [u16str, Nat.shiftRight_eq_div_pow]
      omega
    · have h3 : i3.val = 8 := by scalar_tac
      rw [hi, h3, List.getD_append_right _ _ _ _ (by omega), hlen]
      simp [u16str, Nat.shiftRight_eq_div_pow]
    · have h3 : i3.val = 4 := by scalar_tac
      rw [hi, h3, List.getD_append_right _ _ _ _ (by omega), hlen]
      simp [u16str, Nat.shiftRight_eq_div_pow]
      omega

/-- A chain from a step before the last is the chain from the next step,
from the hash of the value. -/
theorem chain_succ (I : Bytes) (q i a : Nat) (y : Bytes) (h : a < 15) :
    chain I q i a y
      = chain I q i (a + 1) (Spec.Sha256.sha256 (I ++ u32str q ++ u16str i ++ u8str a ++ y)) := by
  simp only [chain, w]
  rw [show 2 ^ 4 - 1 - a = (2 ^ 4 - 1 - (a + 1)) + 1 by omega, List.range'_succ]
  rfl

/-- A chain from its last step is the value. -/
theorem chain_last (I : Bytes) (q i : Nat) (y : Bytes) : chain I q i 15 y = y := by
  simp [chain, w]

/-- The loop of `end_of`. Invariant: the end of the chain from here is the
end that is looked for. -/
theorem end_of_loop_spec (hash : sha256.Hash) (I : Bytes) (q i : Nat) (target : Bytes)
    (value : Array U8 32#usize) (j : U8) (hhash : Hashes hash (I ++ u32str q ++ u16str i))
    (h : j.val ≤ 15 ∧ chain I q i j.val (bs value) = target) :
    lms.end_of_loop hash value j ⦃ r => bs r = target ⦄ := by
  unfold lms.end_of_loop
  apply loop.spec_decr_nat (fun p => 15 - p.2.val)
    (fun p => p.2.val ≤ 15 ∧ chain I q i p.2.val (bs p.1) = target) _ _ _ ?_ h
  rintro ⟨value, j⟩ ⟨hle, h⟩
  simp only [lms.end_of_loop.body, LAST_eq]
  simp only at hle h
  split
  case isFalse =>
    have hj : j.val = 15 := by scalar_tac
    rw [hj, chain_last] at h
    simpa using h
  case isTrue =>
    have hlt : j.val < 15 := by scalar_tac
    step with with_spec hash j _ hhash as ⟨h1, hh1⟩
    step with with_value_spec h1 value _ hh1 as ⟨h2, hh2⟩
    step with finish_spec h2 _ hh2 as ⟨value1, hvalue1⟩
    step as ⟨j1, hj1⟩
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    rw [← h, chain_succ _ _ _ _ _ hlt, hj1, hvalue1, u8str, ← byte_eq j j.val (by scalar_tac)]

/-- `end_of` never fails and gives the end of a chain. -/
theorem end_of_spec (leaf : sha256.Hash) (I : Bytes) (q : Nat) (i : U16) (first : U8)
    (value : Array U8 32#usize) (hleaf : Hashes leaf (I ++ u32str q)) (hfirst : first.val ≤ 15) :
    lms.end_of leaf i first value ⦃ r => bs r = chain I q i.val first.val (bs value) ⦄ := by
  unfold lms.end_of
  step with with_two_spec leaf i _ hleaf as ⟨hash, hhash⟩
  exact end_of_loop_spec hash I q i.val _ value first hhash ⟨hfirst, rfl⟩

/-- The ends of the first `k` chains, one after the other. -/
def ends (I : Bytes) (q : Nat) (Q : Bytes) (y : Nat → Bytes) (k : Nat) : Bytes :=
  ((List.range k).map fun i => chain I q i (coef (Q ++ u16str (cksm Q)) i w) (y i)).flatten

theorem ends_succ (I : Bytes) (q : Nat) (Q : Bytes) (y : Nat → Bytes) (k : Nat) :
    ends I q Q y (k + 1) = ends I q Q y k ++ chain I q k (coef (Q ++ u16str (cksm Q)) k 4) (y k) := by
  simp [ends, List.range_succ, w]

/-- The loop of `one_time_key`. Invariant: the hash has taken the ends of
the chains up to `i`. -/
theorem one_time_key_loop_spec (leaf : sha256.Hash) (signature : Slice U8)
    (hashed : Array U8 32#usize) (sum : U16) (hash : sha256.Hash) (i : Usize)
    (I first : Bytes) (q : Nat) (y : Nat → Bytes)
    (hleaf : Hashes leaf (I ++ u32str q)) (hsum : sum.val = cksm (bs hashed))
    (hsignature : 2184 ≤ signature.length)
    (hy : ∀ k, y k = slice (input signature) (40 + 32 * k) 32)
    (h : i.val ≤ 67 ∧ Hashes hash (first ++ ends I q (bs hashed) y i.val)) :
    lms.one_time_key_loop leaf signature hashed sum hash i
      ⦃ r => Hashes r (first ++ ends I q (bs hashed) y 67) ⦄ := by
  unfold lms.one_time_key_loop
  apply loop.spec_decr_nat (fun p => 67 - p.2.val)
    (fun p => p.2.val ≤ 67 ∧ Hashes p.1 (first ++ ends I q (bs hashed) y p.2.val)) _ _ _ ?_ h
  rintro ⟨hash, i⟩ ⟨hle, h⟩
  simp only [lms.one_time_key_loop.body, CHAINS_eq, VALUES_eq]
  simp only at hle h
  split
  case isFalse =>
    have hi : i.val = 67 := by scalar_tac
    simpa [hi] using h
  case isTrue =>
    have hlt : i.val < 67 := by scalar_tac
    step with step_spec hashed sum i hlt as ⟨a, ha⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step with value_at_spec signature i3 (by scalar_tac) as ⟨value, hvalue⟩
    have ha15 : a.val ≤ 15 := by rw [ha]; exact coef_le _ _
    step with end_of_spec leaf I q i1 a value hleaf ha15 as ⟨reached, hreached⟩
    step with with_value_spec hash reached _ h as ⟨hash1, hhash1⟩
    step as ⟨i4, hi4⟩
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    have hi1' : i1.val = i.val := by simp [hi1, UScalar.cast_val_eq]; scalar_tac
    rw [hi4, ends_succ, ← List.append_assoc, hy, ← hsum, ← ha]
    simpa [hreached, hi1', hvalue, hi3, hi2] using hhash1

/-- `one_time_key` never fails and gives the candidate for the one-time
key (algorithm 4b). -/
theorem one_time_key_spec (leaf : sha256.Hash) (message signature : Slice U8) (I : Bytes)
    (q : Nat) (hleaf : Hashes leaf (I ++ u32str q)) (hsignature : 2184 ≤ signature.length) :
    lms.one_time_key leaf message signature
      ⦃ r => bs r = Kc I q (slice (input signature) 8 32)
        (fun k => slice (input signature) (40 + 32 * k) 32) (input message) ⦄ := by
  unfold lms.one_time_key
  simp only [OF_MESSAGE_eq, OF_ENDS_eq, RANDOM_eq, VALUES_eq]
  step with with_two_spec leaf _ _ hleaf as ⟨h, hh⟩
  step with with_bytes_spec h signature 8#usize 40#usize _ hh (by scalar_tac) as ⟨randomized, hrandomized⟩
  step with with_bytes_spec randomized message 0#usize message.len _ hrandomized
    (by scalar_tac) as ⟨h1, hh1⟩
  step with finish_spec h1 _ hh1 as ⟨hashed, hhashed⟩
  step with checksum_spec hashed as ⟨sum, hsum⟩
  step with with_two_spec leaf _ _ hleaf as ⟨hash, hhash⟩
  step with one_time_key_loop_spec leaf signature hashed sum hash 0#usize I _ q
    (fun k => slice (input signature) (40 + 32 * k) 32) hleaf hsum hsignature (fun _ => rfl)
    ⟨by simp, by simpa [ends] using hhash⟩ as ⟨hash1, hhash1⟩
  step with finish_spec hash1 _ hhash1 as ⟨r, hr⟩
  have hmessage : slice (input message) 0 (message.len.val - 0) = input message := by
    simp [slice, input]
  rw [hmessage] at hhashed
  rw [hr, hhashed]
  simp [Kc, ends, D_MESG, D_PBLC, p, w]

/-- The node and its value after `k` steps up the tree. -/
def climb (I : Bytes) (path : Nat → Bytes) (start : Nat × Bytes) (k : Nat) : Nat × Bytes :=
  (List.range k).foldl (up I path) start

theorem climb_succ (I : Bytes) (path : Nat → Bytes) (start : Nat × Bytes) (k : Nat) :
    climb I path start (k + 1) = up I path (climb I path start k) k := by
  simp [climb, List.range_succ]

/-- A number of 32 bits as a number of the size of an address. -/
theorem cast_usize (x : U32) : (UScalar.cast UScalarTy.Usize x).val = x.val := by
  have := x.hBounds
  rw [UScalar.cast_val_eq]
  cases System.Platform.numBits_eq <;> simp_all
  scalar_tac

/-- The loop of `top_of`. Invariant: the node and its value are those
after `level` steps. -/
theorem top_of_loop_spec (tree : sha256.Hash) (height : U32) (signature : Slice U8)
    (node : U32) (value : Array U8 32#usize) (level : Usize) (I : Bytes) (path : Nat → Bytes)
    (start : Nat × Bytes) (htree : Hashes tree I)
    (hsignature : signature.length = 2188 + 32 * height.val)
    (hpath : ∀ k, path k = slice (input signature) (2188 + 32 * k) 32)
    (h : level.val ≤ height.val ∧ (node.val, bs value) = climb I path start level.val) :
    lms.top_of_loop tree height signature node value level
      ⦃ r => bs r = (climb I path start height.val).2 ⦄ := by
  unfold lms.top_of_loop
  apply loop.spec_decr_nat (fun p => height.val - p.2.2.val)
    (fun p => p.2.2.val ≤ height.val
      ∧ (p.1.val, bs p.2.1) = climb I path start p.2.2.val) _ _ _ ?_ h
  rintro ⟨node, value, level⟩ ⟨hle, h⟩
  simp only [lms.top_of_loop.body, PATH_eq, OF_NODES_eq]
  simp only at hle h
  step as ⟨i, hi⟩
  have hi' : i.val = height.val := by rw [hi, cast_usize]
  split
  case isFalse =>
    have hlevel : level.val = height.val := by scalar_tac
    rw [hlevel] at h
    simp [← h]
  case isTrue =>
    have hlt : level.val < height.val := by scalar_tac
    step as ⟨i1, hi1⟩
    step as ⟨other, hother⟩
    step as ⟨i2, hi2⟩
    step with with_four_spec tree i2 _ htree as ⟨h1, hh1⟩
    step with with_two_spec h1 _ _ hh1 as ⟨above, habove⟩
    step as ⟨i3, hi3⟩
    have hslice : slice (input signature) other.val 32 = path level.val := by
      rw [hpath, hother, hi1]
    by_cases hodd : i3 = 1#u32
    · simp only [hodd, ite_true]
      have hodd' : node.val % 2 = 1 := by scalar_tac
      step as ⟨i4, hi4⟩
      step with with_bytes_spec above signature other i4 _ habove (by scalar_tac) as ⟨h2, hh2⟩
      step with with_value_spec h2 value _ hh2 as ⟨h3, hh3⟩
      step with finish_spec h3 _ hh3 as ⟨value1, hvalue1⟩
      step as ⟨level1, hlevel1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have hwidth : i4.val - other.val = 32 := by scalar_tac
      rw [hlevel1, climb_succ, ← h, hvalue1, hwidth, hslice]
      simp [up, hodd', hi2, D_INTR]
    · simp only [hodd, ite_false]
      have hodd' : ¬ node.val % 2 = 1 := by scalar_tac
      step with with_value_spec above value _ habove as ⟨h2, hh2⟩
      step as ⟨i4, hi4⟩
      step with with_bytes_spec h2 signature other i4 _ hh2 (by scalar_tac) as ⟨h3, hh3⟩
      step with finish_spec h3 _ hh3 as ⟨value1, hvalue1⟩
      step as ⟨level1, hlevel1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have hwidth : i4.val - other.val = 32 := by scalar_tac
      rw [hlevel1, climb_succ, ← h, hvalue1, hwidth, hslice]
      simp [up, hodd', hi2, D_INTR]

/-- `top_of` never fails and gives the candidate for the top of the tree
(algorithm 6a). -/
theorem top_of_spec (tree : sha256.Hash) (height leaf : U32) (key : Array U8 32#usize)
    (signature : Slice U8) (I : Bytes) (htree : Hashes tree I) (hheight : height.val ≤ 25)
    (hleaf : leaf.val < 2 ^ height.val)
    (hsignature : signature.length = 2188 + 32 * height.val) :
    lms.top_of tree height leaf key signature
      ⦃ r => bs r = Tc I height.val leaf.val (bs key)
        (fun k => slice (input signature) (2188 + 32 * k) 32) ⦄ := by
  unfold lms.top_of
  simp only [OF_LEAF_eq]
  have hpow : 2 ^ height.val ≤ 2 ^ 25 := Nat.pow_le_pow_right (by omega) hheight
  step as ⟨i, hi⟩
  have hi' : i.val = 2 ^ height.val := by
    have hsize : U32.size = 2 ^ 32 := by scalar_tac
    rw [hi, hsize, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  step as ⟨node, hnode⟩
  step with with_four_spec tree node _ htree as ⟨h, hh⟩
  step with with_two_spec h _ _ hh as ⟨h1, hh1⟩
  step with with_value_spec h1 key _ hh1 as ⟨h2, hh2⟩
  step with finish_spec h2 _ hh2 as ⟨value, hvalue⟩
  step with top_of_loop_spec tree height signature node value 0#usize I
    (fun k => slice (input signature) (2188 + 32 * k) 32) (node.val, bs value) htree hsignature
    (fun _ => rfl) ⟨by scalar_tac, by simp [climb]⟩ as ⟨r, hr⟩
  rw [hr, hvalue, hnode, hi']
  simp [Tc, climb, D_LEAF]

/-- The loop of `same`. Invariant: `same` says whether the first `i` bytes
are the same. -/
theorem same_loop_spec (value : Array U8 32#usize) (bytes : Slice U8) (place : Usize)
    (same : Bool) (i : Usize) (hfits : place.val + 32 ≤ bytes.length)
    (h : i.val ≤ 32
      ∧ (same = true ↔ (bs value).take i.val = slice (input bytes) place.val i.val)) :
    lms.same_loop value bytes place same i
      ⦃ r => r = true ↔ bs value = slice (input bytes) place.val 32 ⦄ := by
  unfold lms.same_loop
  apply loop.spec_decr_nat (fun p => 32 - p.2.val)
    (fun p => p.2.val ≤ 32
      ∧ (p.1 = true ↔ (bs value).take p.2.val = slice (input bytes) place.val p.2.val))
    _ _ _ ?_ h
  rintro ⟨same, i⟩ ⟨hle, h⟩
  simp only [lms.same_loop.body]
  simp only at hle h
  have hlen : (bs value).length = 32 := by simp [bs]
  split
  case isFalse =>
    have hi : i.val = 32 := by scalar_tac
    rw [hi, List.take_of_length_le (by omega)] at h
    simpa using h
  case isTrue =>
    have hlt : i.val < 32 := by scalar_tac
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have hin : place.val + i.val < (input bytes).length := by simp [input]; scalar_tac
    have hsucc : (bs value).take (i.val + 1) = slice (input bytes) place.val (i.val + 1)
        ↔ ((bs value).take i.val = slice (input bytes) place.val i.val ∧ i1 = i3) := by
      have hbytes : (bs value)[i.val] = i1.bv := by simp [bs, hi1]
      have hinput : (input bytes)[place.val + i.val] = i3.bv := by simp [input, hi3, hi2]
      rw [List.take_succ_eq_append_getElem (by omega), slice_succ _ _ _ hin, hbytes, hinput]
      constructor
      · intro heq
        have hparts := List.append_inj' heq rfl
        refine ⟨hparts.1, ?_⟩
        have hbv : i1.bv = i3.bv := by simpa using hparts.2
        cases i1
        cases i3
        simp_all
      · rintro ⟨hfirst, hlast⟩
        rw [hfirst, hlast]
    by_cases hsame : i1 = i3
    · simp only [hsame, bne_self_eq_false, Bool.false_eq_true, ite_false]
      step as ⟨i4, hi4⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi4, hsucc, h]
      simp [hsame]
    · have hne : (i1 != i3) = true := by simpa using hsame
      simp only [hne, ite_true]
      step as ⟨i4, hi4⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi4, hsucc]
      simp [hsame]

/-- `same` never fails and says whether 32 bytes of a slice are a value. -/
theorem same_spec (value : Array U8 32#usize) (bytes : Slice U8) (place : Usize)
    (hfits : place.val + 32 ≤ bytes.length) :
    lms.same value bytes place
      ⦃ r => r = true ↔ bs value = slice (input bytes) place.val 32 ⦄ := by
  unfold lms.same
  exact same_loop_spec value bytes place true 0#usize hfits ⟨by simp, by simp [slice]⟩

/-- A tree of a type that the RFC has is at most 25 levels high. -/
theorem height_le (type h : Nat) (hsome : height type = some h) : h ≤ 25 := by
  unfold height at hsome
  split at hsome <;> simp_all

/-- `height_of` never fails and gives the height that the RFC gives. -/
theorem height_of_spec (tree : U32) :
    lms.height_of tree ⦃ r => r.map (·.val) = height tree.val ⦄ := by
  unfold lms.height_of
  split
  case h_6 h5 h6 h7 h8 h9 =>
    have n5 : tree.val ≠ 5 := fun h => h5 (UScalar.eq_of_val_eq h)
    have n6 : tree.val ≠ 6 := fun h => h6 (UScalar.eq_of_val_eq h)
    have n7 : tree.val ≠ 7 := fun h => h7 (UScalar.eq_of_val_eq h)
    have n8 : tree.val ≠ 8 := fun h => h8 (UScalar.eq_of_val_eq h)
    have n9 : tree.val ≠ 9 := fun h => h9 (UScalar.eq_of_val_eq h)
    have hnone : height tree.val = none := by
      unfold height
      split <;> first | rfl | omega
    simp [hnone]
  all_goals (simp; rfl)

/-- The number that four bytes from a place are. -/
theorem strTou32_slice (bytes : Bytes) (start : Nat) :
    strTou32 (slice bytes start 4) = strTou32 (bytes.drop start) := by
  simp [strTou32, slice, List.take_take]

/-- `form` never fails. It refuses what the RFC refuses for its form, and
otherwise gives the height of the tree and the number of the leaf. -/
theorem form_spec (key signature : Slice U8) :
    lms.form key signature ⦃ r => match r with
      | none => form (input key) (input signature) = none
      | some (tall, leaf) => form (input key) (input signature) = some (tall.val, leaf.val)
          ∧ key.length = 56 ∧ signature.length = 2188 + 32 * tall.val ∧ tall.val ≤ 25
          ∧ leaf.val < 2 ^ tall.val ⦄ := by
  unfold lms.form
  simp only [KEY_eq, ONE_TIME_eq, PATH_eq, TREE_eq]
  have hklen : (input key).length = key.length := by simp [input]
  have hslen : (input signature).length = signature.length := by simp [input]
  split
  case isTrue hne =>
    have : key.length ≠ 56 := by scalar_tac
    simp [form, hklen, this]
  case isFalse heq =>
    have hk : key.length = 56 := by scalar_tac
    step with number_spec key 0#usize (by scalar_tac) as ⟨tree, htree⟩
    step with number_spec key 4#usize (by scalar_tac) as ⟨i1, hi1⟩
    have hK : strTou32 (input key) = tree.val := by simpa using htree.symm
    have hK4 : strTou32 (slice (input key) 4 4) = i1.val := by
      rw [strTou32_slice]
      exact hi1.symm
    split
    case isTrue hne =>
      have : i1.val ≠ 3 := by scalar_tac
      simp [form, hklen, hk, hK4, this, lmotsType]
    case isFalse heq1 =>
      have h1 : i1.val = 3 := by scalar_tac
      step with height_of_spec tree as ⟨o, ho⟩
      cases o with
      | none =>
        have hh : height tree.val = none := by simpa using ho.symm
        simp [form, hklen, hk, hK4, h1, lmotsType, hK, hh]
      | some tall =>
        have hh : height tree.val = some tall.val := by simpa using ho.symm
        have hh25 := height_le _ _ hh
        simp only []
        step as ⟨i3, hi3⟩
        have hi3' : i3.val = tall.val := by rw [hi3, cast_usize]
        step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        split
        case isTrue hne =>
          have : signature.length ≠ 2188 + 32 * tall.val := by scalar_tac
          simp [form, hklen, hslen, hk, hK4, h1, lmotsType, hK, hh, n, p, this]
        case isFalse heq2 =>
          have hs : signature.length = 2188 + 32 * tall.val := by scalar_tac
          step with number_spec signature 4#usize (by scalar_tac) as ⟨i6, hi6⟩
          have hS4 : strTou32 (slice (input signature) 4 4) = i6.val := by
            rw [strTou32_slice]
            exact hi6.symm
          split
          case isTrue hne =>
            have : i6.val ≠ 3 := by scalar_tac
            simp [form, hklen, hslen, hk, hK4, h1, lmotsType, hK, hh, n, p, hs, hS4, this]
          case isFalse heq3 =>
            have h6 : i6.val = 3 := by scalar_tac
            step with number_spec signature 2184#usize (by scalar_tac) as ⟨i7, hi7⟩
            have hST : strTou32 (slice (input signature) 2184 4) = i7.val := by
              rw [strTou32_slice]
              exact hi7.symm
            split
            case isTrue hne =>
              have : i7.val ≠ tree.val := by scalar_tac
              simp [form, hklen, hslen, hk, hK4, h1, lmotsType, hK, hh, n, p, hs, hS4, h6, hST,
                this]
            case isFalse heq4 =>
              have h7 : i7.val = tree.val := by scalar_tac
              step with number_spec signature 0#usize (by scalar_tac) as ⟨leaf, hleaf⟩
              have hS : strTou32 (input signature) = leaf.val := by simpa using hleaf.symm
              have hpow : 2 ^ tall.val ≤ 2 ^ 25 := Nat.pow_le_pow_right (by omega) hh25
              step as ⟨i8, hi8⟩
              have hi8' : i8.val = 2 ^ tall.val := by
                have hsize : U32.size = 2 ^ 32 := by scalar_tac
                rw [hi8, hsize, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
              split
              case isTrue hge =>
                have : 2 ^ tall.val ≤ leaf.val := by scalar_tac
                simp [form, hklen, hslen, hk, hK4, h1, lmotsType, hK, hh, n, p, hs, hS4, h6, hST,
                  h7, hS, this]
              case isFalse hlt =>
                have : leaf.val < 2 ^ tall.val := by scalar_tac
                simp [form, hklen, hslen, hk, hK4, h1, lmotsType, hK, hh, n, p, hs, hS4, h6, hST,
                  h7, hS, this, hh25]

/-- `verify` never fails, whatever bytes it is given, and says whether the
signature is valid for the message and the key as RFC 8554 defines it. -/
-- PROVES: REQ-LMS-001
-- PROVES: REQ-KRN-001
@[step]
theorem verify_spec (key message signature : Slice U8) :
    lms.verify key message signature
      ⦃ r => r = Spec.Lms.verify (input key) (input message) (input signature) ⦄ := by
  unfold lms.verify
  step with form_spec key signature as ⟨o, ho⟩
  cases o with
  | none =>
    have hform : form (input key) (input signature) = none := by simpa using ho
    simp [Spec.Lms.verify, hform]
  | some pair =>
    obtain ⟨tall, leaf⟩ := pair
    obtain ⟨hform, hk, hs, h25, hq⟩ := ho
    simp only []
    step with with_bytes_spec sha256.NONE key 8#usize 24#usize [] Sha256.none_spec
      (by scalar_tac) as ⟨tree, htree⟩
    have htree' : Hashes tree (slice (input key) 8 16) := by simpa using htree
    step with with_four_spec tree leaf _ htree' as ⟨h, hh⟩
    step with one_time_key_spec h message signature _ leaf.val hh (by scalar_tac)
      as ⟨one_time, hone⟩
    step with top_of_spec tree tall leaf one_time signature _ htree' h25 hq hs as ⟨top, htop⟩
    step with same_spec top key 24#usize (by scalar_tac) as ⟨r, hr⟩
    rw [htop, hone] at hr
    simp only [Spec.Lms.verify, hform]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    exact hr

end DeRTOS.Proofs.Lms
