import DeRTOS.Proofs.Sha256
import DeRTOS.Spec.Hmac

/-!
# Proofs of HMAC-SHA-256

The function of the core never fails and computes HMAC-SHA-256 as the
specification states it, from what is proven of SHA-256. And the
specification is checked against RFC 4231 where that can be done.
-/

open Aeneas Aeneas.Std Result ControlFlow
open dertos_core

namespace DeRTOS.Proofs.Hmac

open DeRTOS.Spec.Sha256 DeRTOS.Spec.Hmac DeRTOS.Proofs.Sha256

set_option maxRecDepth 100000 in
-- PROVES: REQ-MAC-001
/-- The specification gives the HMAC that RFC 4231 prints for its second
test case: the key "Jefe" and the message "what do ya want for nothing?". -/
theorem hmac_jefe :
    Spec.Hmac.hmac [0x4a#8, 0x65#8, 0x66#8, 0x65#8]
      [0x77#8, 0x68#8, 0x61#8, 0x74#8, 0x20#8, 0x64#8, 0x6f#8, 0x20#8,
       0x79#8, 0x61#8, 0x20#8, 0x77#8, 0x61#8, 0x6e#8, 0x74#8, 0x20#8,
       0x66#8, 0x6f#8, 0x72#8, 0x20#8, 0x6e#8, 0x6f#8, 0x74#8, 0x68#8,
       0x69#8, 0x6e#8, 0x67#8, 0x3f#8] =
    [0x5b#8, 0xdc#8, 0xc1#8, 0x46#8, 0xbf#8, 0x60#8, 0x75#8, 0x4e#8,
     0x6a#8, 0x04#8, 0x24#8, 0x26#8, 0x08#8, 0x95#8, 0x75#8, 0xc7#8,
     0x5a#8, 0x00#8, 0x3f#8, 0x08#8, 0x9d#8, 0x27#8, 0x39#8, 0x83#8,
     0x9d#8, 0xec#8, 0x58#8, 0xb9#8, 0x64#8, 0xec#8, 0x38#8, 0x43#8] := by
  decide +kernel

-- PROVES: REQ-MAC-001
/-- A key with zeros at its end gives the HMAC of the key, as long as both
fit in a block: so the key of 32 bytes that the core takes stands for every
shorter key that is filled up with zeros. -/
theorem hmac_zeros (key message : List (BitVec 8)) (n : Nat) (h : key.length + n ≤ 64) :
    Spec.Hmac.hmac (key ++ List.replicate n 0#8) message = Spec.Hmac.hmac key message := by
  have hpad : ∀ pad, padded (key ++ List.replicate n 0#8) pad = padded key pad := by
    intro pad
    simp only [padded, List.length_append, List.length_replicate, List.append_assoc,
      List.replicate_append_replicate]
    congr 3
    omega
  simp only [Spec.Hmac.hmac, hpad]

/-- The block of a key of 32 bytes has 64. -/
theorem length_padded (key : Array U8 32#usize) (pad : BitVec 8) :
    (padded (bs key) pad).length = 64 := by
  simp [padded, bs]

/-- Byte `i` of the block of a key of 32 bytes: that of the key joined with
the pad, or the pad alone. -/
theorem padded_getElem (key : Array U8 32#usize) (pad : BitVec 8) (i : Nat)
    (hi : i < (padded (bs key) pad).length) :
    (padded (bs key) pad)[i] = if i < 32 then (bs key).getD i 0 ^^^ pad else pad := by
  have hk : (bs key).length = 32 := by simp [bs]
  simp only [padded, List.getElem_map]
  split
  case isTrue h =>
    rw [List.getElem_append_left (by omega), List.getD_eq_getElem _ _ (by omega)]
  case isFalse h =>
    rw [List.getElem_append_right (by omega)]
    simp

/-- The first loop of `block`. Invariant: the hash has taken the first `i`
bytes of the block, those of the key. -/
theorem block_loop0_spec (key : Array U8 32#usize) (pad : U8) (hash : sha256.Hash) (i : Usize)
    (h : i.val ≤ 32 ∧ Hashes hash ((padded (bs key) pad.bv).take i.val)) :
    hmac.block_loop0 key pad hash i
      ⦃ r => r.2.val = 32 ∧ Hashes r.1 ((padded (bs key) pad.bv).take 32) ⦄ := by
  unfold hmac.block_loop0
  apply loop.spec_decr_nat (fun p => 32 - p.2.val)
    (fun p => p.2.val ≤ 32 ∧ Hashes p.1 ((padded (bs key) pad.bv).take p.2.val)) _ _ _ ?_ h
  rintro ⟨hash, i⟩ ⟨hle, h⟩
  simp only [hmac.block_loop0.body]
  simp only at hle h
  have hlen := length_padded key pad.bv
  split
  case isFalse =>
    have : i.val = 32 := by scalar_tac
    simp_all
  case isTrue =>
    have hlt' : i.val < (padded (bs key) pad.bv).length := by rw [hlen]; scalar_tac
    have htake := List.take_succ_eq_append_getElem hlt'
    rw [padded_getElem key pad.bv i.val hlt', ite_eq_left (by scalar_tac)] at htake
    step as ⟨k, hk⟩
    step as ⟨byte, _, hbyte⟩
    step with with_spec hash byte _ h as ⟨hash1, hhash1⟩
    step as ⟨i1, hi1⟩
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    rw [hi1, htake, bs_getD key i.val (by scalar_tac)]
    have hb : byte.bv = (key.val[i.val]'(by scalar_tac)).bv ^^^ pad.bv := by
      subst hk
      exact hbyte
    rw [← hb]
    exact hhash1

/-- The second loop of `block`. Invariant: the hash has taken the first `i`
bytes of the block. -/
theorem block_loop1_spec (key : Array U8 32#usize) (pad : U8) (hash : sha256.Hash) (i : Usize)
    (h : 32 ≤ i.val ∧ i.val ≤ 64 ∧ Hashes hash ((padded (bs key) pad.bv).take i.val)) :
    hmac.block_loop1 pad hash i ⦃ r => Hashes r (padded (bs key) pad.bv) ⦄ := by
  unfold hmac.block_loop1
  apply loop.spec_decr_nat (fun p => 64 - p.2.val)
    (fun p => 32 ≤ p.2.val ∧ p.2.val ≤ 64 ∧ Hashes p.1 ((padded (bs key) pad.bv).take p.2.val))
    _ _ _ ?_ h
  rintro ⟨hash, i⟩ ⟨hge, hle, h⟩
  simp only [hmac.block_loop1.body]
  simp only at hge hle h
  have hlen := length_padded key pad.bv
  split
  case isFalse =>
    have : (padded (bs key) pad.bv).take i.val = padded (bs key) pad.bv :=
      List.take_of_length_le (by rw [hlen]; scalar_tac)
    simp_all
  case isTrue =>
    have hlt' : i.val < (padded (bs key) pad.bv).length := by rw [hlen]; scalar_tac
    have htake := List.take_succ_eq_append_getElem hlt'
    rw [padded_getElem key pad.bv i.val hlt', ite_eq_right (by scalar_tac)] at htake
    step with with_spec hash pad _ h as ⟨hash1, hhash1⟩
    step as ⟨i1, hi1⟩
    refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
    rw [hi1, htake]
    exact hhash1

/-- `block` never fails and gives the hash, not yet finished, of the block
of the key. -/
theorem block_spec (key : Array U8 32#usize) (pad : U8) :
    hmac.block key pad ⦃ r => Hashes r (padded (bs key) pad.bv) ⦄ := by
  unfold hmac.block
  step with block_loop0_spec key pad sha256.NONE 0#usize ⟨by simp, by simpa using none_spec⟩
    as ⟨hash, i, hi, hhash⟩
  exact block_loop1_spec key pad hash i ⟨by omega, by omega, by rw [hi]; exact hhash⟩

/-- What a key made ready for HMAC has to do with the key: its two hashes
have taken the key's block joined with the inner and with the outer pad. -/
def Ready (keyed : hmac.Keyed) (key : List (BitVec 8)) : Prop :=
  Hashes keyed.inner (padded key 0x36#8) ∧ Hashes keyed.outer (padded key 0x5c#8)

-- PROVES: REQ-KRN-001
-- PROVES: REQ-MAC-001
/-- `keyed` never fails and makes the key ready. The fields of a key made
ready are private, and the core has no unsafe code: `keyed` is the only way
to one. -/
@[step]
theorem keyed_spec (key : Array U8 32#usize) :
    hmac.keyed key ⦃ r => Ready r (bs key) ⦄ := by
  unfold hmac.keyed
  step with block_spec key hmac.INNER as ⟨inner, hinner⟩
  step with block_spec key hmac.OUTER as ⟨outer, houter⟩
  simp only [hmac.INNER, hmac.OUTER] at hinner houter
  exact ⟨hinner, houter⟩

/-- The first loop of `mac`. Invariant: the hash has taken what it had and
the first `i` bytes of the message. -/
theorem mac_loop0_spec (message : Slice U8) (before : List (BitVec 8)) (hash : sha256.Hash)
    (i : Usize) (h : i.val ≤ message.length ∧ Hashes hash (before ++ (input message).take i.val)) :
    hmac.mac_loop0 message hash i ⦃ r => Hashes r (before ++ input message) ⦄ := by
  unfold hmac.mac_loop0
  apply loop.spec_decr_nat (fun p => message.length - p.2.val)
    (fun p => p.2.val ≤ message.length ∧ Hashes p.1 (before ++ (input message).take p.2.val))
    _ _ _ ?_ h
  rintro ⟨hash, i⟩ ⟨hle, h⟩
  simp only [hmac.mac_loop0.body]
  simp only at hle h
  split
  case isFalse =>
    have : (input message).take i.val = input message :=
      List.take_of_length_le (by simp [input]; scalar_tac)
    simp_all
  case isTrue =>
    have hlt : i.val < message.length := by scalar_tac
    step as ⟨byte, hbyte⟩
    step with with_spec hash byte _ h as ⟨hash1, hhash1⟩
    step as ⟨i1, hi1⟩
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    have hlen : i.val < (input message).length := by simpa [input] using hlt
    rw [hi1, List.take_succ_eq_append_getElem hlen, ← List.append_assoc]
    simpa [input, hbyte] using hhash1

/-- The second loop of `mac`. Invariant: the hash has taken what it had and
the first `i` bytes of the inner hash. -/
theorem mac_loop1_spec (inner : Array U8 32#usize) (before : List (BitVec 8))
    (hash : sha256.Hash) (i : Usize)
    (h : i.val ≤ 32 ∧ Hashes hash (before ++ (bs inner).take i.val)) :
    hmac.mac_loop1 inner hash i ⦃ r => Hashes r (before ++ bs inner) ⦄ := by
  unfold hmac.mac_loop1
  apply loop.spec_decr_nat (fun p => 32 - p.2.val)
    (fun p => p.2.val ≤ 32 ∧ Hashes p.1 (before ++ (bs inner).take p.2.val)) _ _ _ ?_ h
  rintro ⟨hash, i⟩ ⟨hle, h⟩
  simp only [hmac.mac_loop1.body]
  simp only at hle h
  have hk : (bs inner).length = 32 := by simp [bs]
  split
  case isFalse =>
    have : (bs inner).take i.val = bs inner := List.take_of_length_le (by rw [hk]; scalar_tac)
    simp_all
  case isTrue =>
    step as ⟨byte, hbyte⟩
    step with with_spec hash byte _ h as ⟨hash1, hhash1⟩
    step as ⟨i1, hi1⟩
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    have hlen : i.val < (bs inner).length := by rw [hk]; scalar_tac
    rw [hi1, List.take_succ_eq_append_getElem hlen, ← List.append_assoc]
    simpa [bs, hbyte] using hhash1

-- PROVES: REQ-KRN-001
-- PROVES: REQ-MAC-001
/-- `mac` never fails and returns HMAC-SHA-256 of the message with the key
that was made ready. -/
@[step]
theorem mac_spec (keyed : hmac.Keyed) (key : List (BitVec 8)) (message : Slice U8)
    (h : Ready keyed key) :
    hmac.mac keyed message ⦃ r => bs r = Spec.Hmac.hmac key (input message) ⦄ := by
  unfold hmac.mac
  step with mac_loop0_spec message _ keyed.inner 0#usize ⟨by simp, by simpa using h.1⟩
    as ⟨inner1, hinner1⟩
  step with finish_spec inner1 _ hinner1 as ⟨inner2, hinner2⟩
  step with mac_loop1_spec inner2 _ keyed.outer 0#usize ⟨by simp, by simpa using h.2⟩
    as ⟨outer1, houter1⟩
  rw [hinner2] at houter1
  exact finish_spec outer1 _ houter1

-- PROVES: REQ-KRN-001
-- PROVES: REQ-MAC-001
/-- `hmac` never fails and returns HMAC-SHA-256 of the message with the
key. -/
@[step]
theorem hmac_spec (key : Array U8 32#usize) (message : Slice U8) :
    hmac.hmac key message ⦃ r => bs r = Spec.Hmac.hmac (bs key) (input message) ⦄ := by
  unfold hmac.hmac
  step with keyed_spec key as ⟨ready, hready⟩
  exact mac_spec ready _ message hready

end DeRTOS.Proofs.Hmac
