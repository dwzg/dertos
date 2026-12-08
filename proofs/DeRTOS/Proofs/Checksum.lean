import DeRTOS.Spec.Checksum

/-!
# Proofs of the checksum

The functions of the core that compute a checksum never fail and compute
CRC-32C as the specification states it. And the specification is worth
something: two sequences of bytes that differ in one byte, and nowhere else,
have different checksums. That holds because every step of the computation
can be undone.
-/

open Aeneas Aeneas.Std Result ControlFlow
open dertos_core

namespace DeRTOS.Proofs

open DeRTOS.Spec

/-- One step of the division can be undone: the bit that the polynomial sets
at the top says whether it was taken, and the rest is the half. -/
theorem shift_injective : Function.Injective shift := by
  intro a b h
  have odd (x : BitVec 32) : x &&& 1#32 = 1#32 ↔ x.toNat % 2 = 1 := by
    rw [← BitVec.toNat_inj]
    simp [Nat.and_one_is_mod]
  have half {x y : BitVec 32} (h : x >>> 1 = y >>> 1) (hp : x.toNat % 2 = y.toNat % 2) :
      x = y := by
    have := congrArg BitVec.toNat h
    simp [Nat.shiftRight_eq_div_pow] at this
    apply BitVec.eq_of_toNat_eq
    omega
  have top (x y : BitVec 32) : x >>> 1 ≠ (y >>> 1) ^^^ polynomial := by
    intro h
    have := congrArg (fun v => v.getLsbD 31) h
    simp [polynomial] at this
  unfold shift at h
  by_cases ha : a &&& 1#32 = 1#32 <;> by_cases hb : b &&& 1#32 = 1#32 <;> simp only [ha, hb, ite_true, ite_false] at h
  · have h' : a >>> 1 = b >>> 1 := by simpa using h
    exact half h' (by rw [(odd a).mp ha, (odd b).mp hb])
  · exact absurd h.symm (top b a)
  · exact absurd h (top a b)
  · rw [odd] at ha hb
    exact half h (by omega)

/-- Two different checksums stay different when the same byte follows. -/
theorem sumWith_injective_left (byte : BitVec 8) : Function.Injective (sumWith · byte) := by
  intro a b h
  simp only [sumWith] at h
  have h := shift_injective.iterate 8 (by simpa using h)
  simpa using h

/-- Two different bytes after the same bytes give different checksums. -/
theorem sumWith_injective_right (sum : BitVec 32) : Function.Injective (sumWith sum) := by
  intro x y h
  simp only [sumWith] at h
  have h := shift_injective.iterate 8 (by simpa using h)
  have h : x.setWidth 32 = y.setWidth 32 := by simpa using h
  have := congrArg BitVec.toNat h
  simp at this
  apply BitVec.eq_of_toNat_eq
  omega

-- PROVES: REQ-IMG-001
/-- The polynomial of the specification is that of CRC-32C as it is usually
written, 0x1EDC6F41, with its bits in the opposite order. -/
theorem polynomial_reflected : polynomial = (0x1EDC6F41#32).reverse := by
  decide +kernel

-- PROVES: REQ-IMG-001
/-- The specification gives the checksum that is known for the nine bytes
"123456789": the check value of CRC-32C. -/
theorem checksum_check :
    Spec.checksum [0x31#8, 0x32#8, 0x33#8, 0x34#8, 0x35#8, 0x36#8, 0x37#8, 0x38#8, 0x39#8] =
      0xE3069283#32 := by
  decide +kernel

-- PROVES: REQ-IMG-002
/-- A change within one byte changes the checksum, whatever stands before
the byte and after it. -/
theorem checksum_detects (before after : List (BitVec 8)) {old new : BitVec 8} (h : old ≠ new) :
    checksum (before ++ old :: after) ≠ checksum (before ++ new :: after) := by
  simp only [checksum, List.foldl_append, List.foldl_cons]
  generalize List.foldl sumWith 0#32 before = sum
  have hne : sumWith sum old ≠ sumWith sum new := fun heq => h (sumWith_injective_right sum heq)
  generalize sumWith sum old = a at hne
  generalize sumWith sum new = b at hne
  induction after generalizing a b with
  | nil => simpa using hne
  | cons byte rest ih =>
    simp only [List.foldl_cons]
    exact ih _ _ (fun heq => hne (sumWith_injective_left byte heq))

/-- `shift` never fails and is one step of the division. -/
@[step]
theorem shift_spec (rest : U32) :
    checksum.shift rest ⦃ r => r.bv = shift rest.bv ⦄ := by
  unfold checksum.shift
  step as ⟨low, _, hlow⟩
  have hodd : low = 1#u32 ↔ rest.bv &&& 1#32 = 1#32 := by
    rw [UScalar.eq_equiv_bv_eq]
    simp [hlow]
  split
  · rename_i h
    step as ⟨half, _, hhalf⟩
    simp [shift, hodd.mp h, hhalf, checksum.POLYNOMIAL, polynomial]
  · rename_i h
    step as ⟨half, _, hhalf⟩
    simp [shift, mt hodd.mpr h, hhalf]

/-- The loop of `with`. Invariant: `rest` is `first` after `bit` steps. -/
theorem with_loop_spec (first rest : U32) (bit : I32)
    (h : 0 ≤ bit.val ∧ bit.val ≤ 8 ∧ rest.bv = shift^[bit.toNat] first.bv) :
    checksum.with_loop rest bit ⦃ r => r.bv = shift^[8] first.bv ⦄ := by
  unfold checksum.with_loop
  apply loop.spec_decr_nat (fun p => 8 - p.2.toNat)
    (fun p => 0 ≤ p.2.val ∧ p.2.val ≤ 8 ∧ p.1.bv = shift^[p.2.toNat] first.bv) _ _ _ ?_ h
  rintro ⟨rest, bit⟩ ⟨hlow, hhigh, h⟩
  simp only [checksum.with_loop.body]
  simp only at hlow hhigh h
  split
  case isFalse =>
    have : bit.toNat = 8 := by scalar_tac
    simp_all
  case isTrue =>
    step as ⟨rest1, hrest1⟩
    step as ⟨bit1, hbit1⟩
    have : bit1.toNat = bit.toNat + 1 := by scalar_tac
    refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
    rw [this, Function.iterate_succ_apply', ← h, hrest1]

-- PROVES: REQ-KRN-001
-- PROVES: REQ-IMG-001
/-- `with` never fails and takes a checksum one byte further. -/
@[step]
theorem with_spec (sum : U32) (byte : U8) :
    checksum.with sum byte ⦃ r => r.bv = sumWith sum.bv byte.bv ⦄ := by
  unfold checksum.with
  simp only [lift]
  have hloop := with_loop_spec (sum ^^^ checksum.ONES ^^^ UScalar.cast .U32 byte)
    (sum ^^^ checksum.ONES ^^^ UScalar.cast .U32 byte) 0#i32 (by simp)
  step with hloop as ⟨rest, hrest⟩
  simp [hrest, sumWith, checksum.ONES]

/-- The bytes of a slice, as bit vectors. -/
def bytes (memory : Slice U8) : List (BitVec 8) := memory.val.map (·.bv)

/-- The loop of `checksum`. Invariant: `sum` is the checksum of the first `i`
bytes. -/
theorem checksum_loop_spec (memory : Slice U8) (sum : U32) (i : Usize)
    (h : i.val ≤ memory.length ∧ sum.bv = Spec.checksum ((bytes memory).take i.val)) :
    checksum.checksum_loop memory sum i ⦃ r => r.bv = Spec.checksum (bytes memory) ⦄ := by
  unfold checksum.checksum_loop
  apply loop.spec_decr_nat (fun p => memory.length - p.2.val)
    (fun p => p.2.val ≤ memory.length ∧ p.1.bv = Spec.checksum ((bytes memory).take p.2.val)) _ _ _ ?_ h
  rintro ⟨sum, i⟩ ⟨hle, h⟩
  simp only [checksum.checksum_loop.body]
  simp only at hle h
  split
  case isFalse =>
    have : (bytes memory).take i.val = bytes memory :=
      List.take_of_length_le (by simp [bytes]; scalar_tac)
    simp_all
  case isTrue =>
    have hlt : i.val < memory.length := by scalar_tac
    step as ⟨byte, hbyte⟩
    step as ⟨sum1, hsum1⟩
    step as ⟨i1, hi1⟩
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    have hlen : i.val < (bytes memory).length := by simpa [bytes] using hlt
    rw [hi1, List.take_succ_eq_append_getElem hlen, hsum1, h]
    simp [Spec.checksum, List.foldl_append, bytes, hbyte]

-- PROVES: REQ-KRN-001
-- PROVES: REQ-IMG-001
/-- `checksum` never fails and returns CRC-32C of the bytes. -/
@[step]
theorem checksum_spec (memory : Slice U8) :
    checksum.checksum memory ⦃ r => r.bv = Spec.checksum (bytes memory) ⦄ := by
  apply checksum_loop_spec
  simp [Spec.checksum, checksum.NONE]

end DeRTOS.Proofs
