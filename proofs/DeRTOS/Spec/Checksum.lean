import DeRTOS.Extracted.DertosCore

/-!
# Checksum specification

CRC-32C (Castagnoli) as it is defined: the bits of every byte from the least
significant, begun with all ones, inverted at the end. Stated over bit
vectors, with none of the functions generated from `dertos-core`.
-/

namespace DeRTOS.Spec

/-- The polynomial of CRC-32C, its bits in the order in which they are used. -/
def polynomial : BitVec 32 := 0x82F63B78#32

/-- The division by the polynomial, one bit further. -/
def shift (rest : BitVec 32) : BitVec 32 :=
  if rest &&& 1#32 = 1#32 then (rest >>> 1) ^^^ polynomial else rest >>> 1

/-- The checksum of some bytes followed by `byte`, where `sum` is the
checksum of those bytes. -/
def sumWith (sum : BitVec 32) (byte : BitVec 8) : BitVec 32 :=
  shift^[8] (sum ^^^ BitVec.allOnes 32 ^^^ byte.setWidth 32) ^^^ BitVec.allOnes 32

/-- CRC-32C of `bytes`. -/
def checksum (bytes : List (BitVec 8)) : BitVec 32 := bytes.foldl sumWith 0#32

end DeRTOS.Spec

