import DeRTOS.Extracted.DertosCore

/-!
# SHA-256 specification

SHA-256 as FIPS 180-4 defines it, stated over bit vectors and lists, with
none of the functions generated from `dertos-core`. Addition is that of bit
vectors of 32 bits, so it is modulo 2^32, as the standard has it.

The standard defines the hash of fewer than 2^64 bits. For more, this
statement takes the number of bits modulo 2^64.
-/

namespace DeRTOS.Spec.Sha256

/-- The eight words before the first block (section 5.3.3). -/
def initial : List (BitVec 32) :=
  [0x6a09e667#32, 0xbb67ae85#32, 0x3c6ef372#32, 0xa54ff53a#32,
   0x510e527f#32, 0x9b05688c#32, 0x1f83d9ab#32, 0x5be0cd19#32]

/-- One word for each of the 64 rounds (section 4.2.2). -/
def rounds : List (BitVec 32) :=
  [0x428a2f98#32, 0x71374491#32, 0xb5c0fbcf#32, 0xe9b5dba5#32,
   0x3956c25b#32, 0x59f111f1#32, 0x923f82a4#32, 0xab1c5ed5#32,
   0xd807aa98#32, 0x12835b01#32, 0x243185be#32, 0x550c7dc3#32,
   0x72be5d74#32, 0x80deb1fe#32, 0x9bdc06a7#32, 0xc19bf174#32,
   0xe49b69c1#32, 0xefbe4786#32, 0x0fc19dc6#32, 0x240ca1cc#32,
   0x2de92c6f#32, 0x4a7484aa#32, 0x5cb0a9dc#32, 0x76f988da#32,
   0x983e5152#32, 0xa831c66d#32, 0xb00327c8#32, 0xbf597fc7#32,
   0xc6e00bf3#32, 0xd5a79147#32, 0x06ca6351#32, 0x14292967#32,
   0x27b70a85#32, 0x2e1b2138#32, 0x4d2c6dfc#32, 0x53380d13#32,
   0x650a7354#32, 0x766a0abb#32, 0x81c2c92e#32, 0x92722c85#32,
   0xa2bfe8a1#32, 0xa81a664b#32, 0xc24b8b70#32, 0xc76c51a3#32,
   0xd192e819#32, 0xd6990624#32, 0xf40e3585#32, 0x106aa070#32,
   0x19a4c116#32, 0x1e376c08#32, 0x2748774c#32, 0x34b0bcb5#32,
   0x391c0cb3#32, 0x4ed8aa4a#32, 0x5b9cca4f#32, 0x682e6ff3#32,
   0x748f82ee#32, 0x78a5636f#32, 0x84c87814#32, 0x8cc70208#32,
   0x90befffa#32, 0xa4506ceb#32, 0xbef9a3f7#32, 0xc67178f2#32]

/-- The functions of section 4.1.2. -/
def choose (x y z : BitVec 32) : BitVec 32 := (x &&& y) ^^^ (~~~x &&& z)

def majority (x y z : BitVec 32) : BitVec 32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

def big0 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22

def big1 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25

def small0 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ x >>> 3

def small1 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ x >>> 10

/-- The sixteen words of a block: four bytes each, the most significant
first. -/
def words (block : List (BitVec 8)) : List (BitVec 32) :=
  (List.range 16).map fun t =>
    block.getD (4 * t) 0 ++ block.getD (4 * t + 1) 0 ++ block.getD (4 * t + 2) 0
      ++ block.getD (4 * t + 3) 0

/-- The word that follows `scheduled` in the schedule of a block (section
6.2.2, step 1), where `scheduled` are the words so far, at least sixteen. -/
def next (scheduled : List (BitVec 32)) : BitVec 32 :=
  let t := scheduled.length
  small1 (scheduled.getD (t - 2) 0) + scheduled.getD (t - 7) 0
    + small0 (scheduled.getD (t - 15) 0) + scheduled.getD (t - 16) 0

/-- The 64 words that the rounds take from a block. -/
def schedule (block : List (BitVec 8)) : List (BitVec 32) :=
  (fun scheduled => scheduled ++ [next scheduled])^[48] (words block)

/-- One round (section 6.2.2, step 3): what the eight words become with the
word of the round and one word of the schedule. -/
def round (v : List (BitVec 32)) (with_ : BitVec 32 × BitVec 32) : List (BitVec 32) :=
  match v with
  | [a, b, c, d, e, f, g, h] =>
    let first := h + big1 e + choose e f g + with_.1 + with_.2
    let second := big0 a + majority a b c
    [first + second, a, b, c, d + first, e, f, g]
  | _ => v

/-- What a block makes of the eight words (section 6.2.2). -/
def compress (state : List (BitVec 32)) (block : List (BitVec 8)) : List (BitVec 32) :=
  List.zipWith (· + ·) state ((rounds.zip (schedule block)).foldl round state)

/-- What follows a message of `length` bytes (section 5.1.1): a one bit,
zero bits up to eight bytes before the end of a block, and the number of
bits of the message in 64 bits, the most significant byte first. -/
def padding (length : Nat) : List (BitVec 8) :=
  0x80#8 :: List.replicate ((119 - length % 64) % 64) 0#8
    ++ (List.range 8).map fun i => (BitVec.ofNat 64 (8 * length) >>> (56 - 8 * i)).setWidth 8

/-- The blocks of some bytes: block `i` is the 64 bytes from byte `64 * i`.
Bytes that do not fill a block are left out. -/
def blocks (bytes : List (BitVec 8)) : List (List (BitVec 8)) :=
  (List.range (bytes.length / 64)).map fun i => (bytes.drop (64 * i)).take 64

/-- The 32 bytes of eight words: four bytes each, the most significant
first. -/
def bytes (state : List (BitVec 32)) : List (BitVec 8) :=
  (List.range 32).map fun i => (state.getD (i / 4) 0 >>> (24 - 8 * (i % 4))).setWidth 8

/-- SHA-256 of `message`. -/
def sha256 (message : List (BitVec 8)) : List (BitVec 8) :=
  bytes ((blocks (message ++ padding message.length)).foldl compress initial)

end DeRTOS.Spec.Sha256
