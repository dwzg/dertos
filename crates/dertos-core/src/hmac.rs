//! HMAC-SHA-256 (RFC 2104, FIPS 198-1) with a key of 32 bytes.
//!
//! A message is authenticated by the hash of the key and the hash of the
//! key and the message. A key of 32 bytes is as long as the hash; RFC 2104
//! fills a key that is shorter than a block with zeros, so a shorter key is
//! this key with zeros at its end.

use crate::sha256::{self, Hash};

/// What the standard joins with the key for the hash inside.
const INNER: u8 = 0x36;

/// What the standard joins with the key for the hash outside.
const OUTER: u8 = 0x5C;

/// The hash, not yet finished, of a block: `key` filled up with zeros,
/// every byte joined with `pad` by exclusive or.
fn block(key: &[u8; 32], pad: u8) -> Hash {
    let mut hash = sha256::NONE;
    let mut i = 0;
    while i < 32 {
        hash = sha256::with(hash, key[i] ^ pad);
        i += 1;
    }
    while i < 64 {
        hash = sha256::with(hash, pad);
        i += 1;
    }
    hash
}

/// A key made ready for HMAC: the hashes, not yet finished, of its block
/// joined with each pad. RFC 2104 (section 4) suggests keeping these, so
/// that each message costs two blocks fewer.
#[derive(Clone, Copy)]
pub struct Keyed {
    /// The hash of the key's block joined with the inner pad.
    inner: Hash,
    /// The hash of the key's block joined with the outer pad.
    outer: Hash,
}

/// `key` made ready for HMAC.
///
/// Proven in `proofs/DeRTOS/Proofs/Hmac.lean`.
// IMPLEMENTS: REQ-MAC-001
// IMPLEMENTS: REQ-KRN-001
pub fn keyed(key: &[u8; 32]) -> Keyed {
    Keyed {
        inner: block(key, INNER),
        outer: block(key, OUTER),
    }
}

/// HMAC-SHA-256 of `message` with the key that `keyed` was made of, for
/// every message of fewer than 2^61 - 64 bytes.
///
/// Proven in `proofs/DeRTOS/Proofs/Hmac.lean`.
// IMPLEMENTS: REQ-MAC-001
// IMPLEMENTS: REQ-KRN-001
pub fn mac(keyed: &Keyed, message: &[u8]) -> [u8; 32] {
    let mut inner = keyed.inner;
    let mut i = 0;
    while i < message.len() {
        inner = sha256::with(inner, message[i]);
        i += 1;
    }
    let inner = sha256::finish(inner);
    let mut outer = keyed.outer;
    let mut i = 0;
    while i < 32 {
        outer = sha256::with(outer, inner[i]);
        i += 1;
    }
    sha256::finish(outer)
}

/// HMAC-SHA-256 of `message` with `key`, for every message of fewer than
/// 2^61 - 64 bytes.
///
/// Proven in `proofs/DeRTOS/Proofs/Hmac.lean`.
// IMPLEMENTS: REQ-MAC-001
// IMPLEMENTS: REQ-KRN-001
pub fn hmac(key: &[u8; 32], message: &[u8]) -> [u8; 32] {
    mac(&keyed(key), message)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The bytes that `written` is, in the usual hexadecimal digits.
    fn bytes<const N: usize>(written: &str) -> [u8; N] {
        let digit = |at: usize| (written.as_bytes()[at] as char).to_digit(16).unwrap() as u8;
        core::array::from_fn(|i| digit(2 * i) << 4 | digit(2 * i + 1))
    }

    /// `short` with zeros at its end: the key that RFC 2104 makes of it.
    fn key(short: &[u8]) -> [u8; 32] {
        core::array::from_fn(|i| short.get(i).copied().unwrap_or(0))
    }

    // The test cases of RFC 4231 whose key is not longer than a block.

    // TESTS: REQ-MAC-001
    #[test]
    fn the_first_case_of_rfc_4231() {
        assert_eq!(
            hmac(&key(&[0x0B; 20]), b"Hi There"),
            bytes("b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7")
        );
    }

    // TESTS: REQ-MAC-001
    #[test]
    fn the_second_case_of_rfc_4231() {
        assert_eq!(
            hmac(&key(b"Jefe"), b"what do ya want for nothing?"),
            bytes("5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843")
        );
    }

    // TESTS: REQ-MAC-001
    #[test]
    fn the_third_case_of_rfc_4231() {
        assert_eq!(
            hmac(&key(&[0xAA; 20]), &[0xDD; 50]),
            bytes("773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe")
        );
    }

    // TESTS: REQ-MAC-001
    #[test]
    fn the_fourth_case_of_rfc_4231() {
        let short: [u8; 25] = core::array::from_fn(|i| i as u8 + 1);
        assert_eq!(
            hmac(&key(&short), &[0xCD; 50]),
            bytes("82558a389a443c0ea4cc819899f2083a85f0faa3e578f8077a2e3ff46729665b")
        );
    }

    // TESTS: REQ-MAC-001
    #[test]
    fn the_fifth_case_of_rfc_4231_cut_to_128_bits() {
        let tag = hmac(&key(&[0x0C; 20]), b"Test With Truncation");
        assert_eq!(tag[..16], bytes::<16>("a3b6167473100ee06e0c796c2955552b"));
    }

    // TESTS: REQ-MAC-001
    #[test]
    fn a_key_made_ready_gives_the_same_as_the_key() {
        let key = key(b"Jefe");
        let ready = keyed(&key);
        for message in [&b""[..], b"what do ya want for nothing?", &[0x5A; 200]] {
            assert_eq!(mac(&ready, message), hmac(&key, message));
        }
    }

    // TESTS: REQ-MAC-001
    #[test]
    fn a_key_of_32_bytes_is_used_whole() {
        let mut longer = [0x0B; 32];
        assert_ne!(
            hmac(&longer, b"Hi There"),
            hmac(&key(&[0x0B; 20]), b"Hi There")
        );
        longer[31] = 0;
        assert_ne!(
            hmac(&longer, b"Hi There"),
            hmac(&key(&[0x0B; 31]), b"Hi Therf")
        );
        assert_eq!(
            hmac(&longer, b"Hi There"),
            hmac(&key(&[0x0B; 31]), b"Hi There")
        );
    }
}
