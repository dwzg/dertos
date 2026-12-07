import DeRTOS.Spec.Sha256

/-!
# LMS specification

The check of an LMS signature as RFC 8554 defines it, stated over lists of
bytes and natural numbers, with none of the functions generated from
`dertos-core`. Of the RFC this is one tree (sections 4 and 5, without the
hierarchy of section 6), with the one-time signatures LMOTS_SHA256_N32_W4
and the trees LMS_SHA256_M32_H5 to H25. The names are those of the RFC.
-/

namespace DeRTOS.Spec.Lms

open Sha256 (sha256)

abbrev Bytes := List (BitVec 8)

/-- A number as one, two or four bytes, the most significant first
(section 3.1.2). -/
def u8str (x : Nat) : Bytes := [BitVec.ofNat 8 x]

def u16str (x : Nat) : Bytes := [BitVec.ofNat 8 (x / 2 ^ 8), BitVec.ofNat 8 x]

def u32str (x : Nat) : Bytes :=
  [BitVec.ofNat 8 (x / 2 ^ 24), BitVec.ofNat 8 (x / 2 ^ 16), BitVec.ofNat 8 (x / 2 ^ 8),
   BitVec.ofNat 8 x]

/-- The number that the first four bytes are. -/
def strTou32 (bytes : Bytes) : Nat :=
  (bytes.take 4).foldl (fun number byte => 256 * number + byte.toNat) 0

/-- `length` bytes from byte `start`. -/
def slice (bytes : Bytes) (start length : Nat) : Bytes := (bytes.drop start).take length

/-- The parameters of LMOTS_SHA256_N32_W4 (table 1) and its type. -/
def n : Nat := 32
def w : Nat := 4
def p : Nat := 67
def ls : Nat := 4
def lmotsType : Nat := 3

/-- What says of a hash what it is of (sections 4.3, 4.5 and 5.3). -/
def D_PBLC : Nat := 0x8080
def D_MESG : Nat := 0x8181
def D_LEAF : Nat := 0x8282
def D_INTR : Nat := 0x8383

/-- Element `i` of a string of bytes that is read as elements of `w` bits
(section 3.1.3). -/
def coef (S : Bytes) (i w : Nat) : Nat :=
  (2 ^ w - 1) &&& ((S.getD (i * w / 8) 0).toNat >>> (8 - (w * (i % (8 / w)) + w)))

/-- The checksum of a hash, a number of 16 bits (algorithm 2). -/
def cksm (S : Bytes) : Nat :=
  (((List.range (n * 8 / w)).map fun i => 2 ^ w - 1 - coef S i w).sum <<< ls) % 2 ^ 16

/-- The end of chain `i` from the value `y` of a signature, which stands at
step `a` (algorithm 4b, the loop over `j`). -/
def chain (I : Bytes) (q i a : Nat) (y : Bytes) : Bytes :=
  (List.range' a (2 ^ w - 1 - a)).foldl
    (fun tmp j => sha256 (I ++ u32str q ++ u16str i ++ u8str j ++ tmp)) y

/-- The candidate for a one-time public key that a signature gives for a
message (algorithm 4b). -/
def Kc (I : Bytes) (q : Nat) (C : Bytes) (y : Nat → Bytes) (message : Bytes) : Bytes :=
  let Q := sha256 (I ++ u32str q ++ u16str D_MESG ++ C ++ message)
  let z := fun i => chain I q i (coef (Q ++ u16str (cksm Q)) i w) (y i)
  sha256 (I ++ u32str q ++ u16str D_PBLC ++ ((List.range p).map z).flatten)

/-- One step up the tree: the number of a node and its value become those
of the node above, with the value of the other node below it. -/
def up (I : Bytes) (path : Nat → Bytes) (below : Nat × Bytes) (i : Nat) : Nat × Bytes :=
  (below.1 / 2,
    if below.1 % 2 = 1 then
      sha256 (I ++ u32str (below.1 / 2) ++ u16str D_INTR ++ path i ++ below.2)
    else
      sha256 (I ++ u32str (below.1 / 2) ++ u16str D_INTR ++ below.2 ++ path i))

/-- The candidate for the top of the tree (algorithm 6a, step 4). The loop
of the RFC runs while the number of the node is more than one. It starts
at `2^h + q` with `q < 2^h`, so that is `h` times. -/
def Tc (I : Bytes) (h q : Nat) (Kc : Bytes) (path : Nat → Bytes) : Bytes :=
  ((List.range h).foldl (up I path)
    (2 ^ h + q, sha256 (I ++ u32str (2 ^ h + q) ++ u16str D_LEAF ++ Kc))).2

/-- The height of a tree, by its type (table 2). -/
def height : Nat → Option Nat
  | 5 => some 5
  | 6 => some 10
  | 7 => some 15
  | 8 => some 20
  | 9 => some 25
  | _ => none

/-- The height of the tree and the number of the leaf, if a key and a
signature have the form that algorithms 6 and 6a ask for. -/
def form (key signature : Bytes) : Option (Nat × Nat) :=
  if key.length ≠ 24 + 32 then none
  else if strTou32 (slice key 4 4) ≠ lmotsType then none
  else match height (strTou32 key) with
    | none => none
    | some h =>
      if signature.length ≠ 12 + n * (p + 1) + 32 * h then none
      else if strTou32 (slice signature 4 4) ≠ lmotsType then none
      else if strTou32 (slice signature (8 + n * (p + 1)) 4) ≠ strTou32 key then none
      else if strTou32 signature ≥ 2 ^ h then none
      else some (h, strTou32 signature)

/-- Whether a signature is valid for a message and a key (algorithms 6 and
6a). -/
def verify (key message signature : Bytes) : Bool :=
  match form key signature with
  | none => false
  | some (h, q) =>
    let I := slice key 8 16
    let C := slice signature 8 n
    let y := fun i => slice signature (8 + n + n * i) n
    let path := fun i => slice signature (12 + n * (p + 1) + 32 * i) 32
    Tc I h q (Kc I q C y message) path = slice key 24 32

end DeRTOS.Spec.Lms
