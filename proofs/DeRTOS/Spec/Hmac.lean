import DeRTOS.Spec.Sha256

/-!
# HMAC-SHA-256 specification

HMAC as RFC 2104 and FIPS 198-1 define it, with SHA-256 for the hash, for a
key that is not longer than a block of 64 bytes. Stated over lists of bytes,
with none of the functions generated from `dertos-core`.
-/

namespace DeRTOS.Spec.Hmac

open DeRTOS.Spec.Sha256

/-- The key filled up with zeros to a block of 64 bytes, every byte joined
with `pad` by exclusive or. -/
def padded (key : List (BitVec 8)) (pad : BitVec 8) : List (BitVec 8) :=
  (key ++ List.replicate (64 - key.length) 0#8).map (· ^^^ pad)

/-- HMAC-SHA-256 of `message` with `key`: the hash of the key joined with
the outer pad and of the hash of the key joined with the inner pad and the
message. It is HMAC for a key of at most 64 bytes; RFC 2104 hashes a longer
key first, which this does not. -/
def hmac (key message : List (BitVec 8)) : List (BitVec 8) :=
  sha256 (padded key 0x5c#8 ++ sha256 (padded key 0x36#8 ++ message))

end DeRTOS.Spec.Hmac
