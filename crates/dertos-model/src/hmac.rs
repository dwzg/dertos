//! The model of HMAC-SHA-256, and the comparison of the core with it.
//!
//! The model states HMAC as RFC 2104 writes it: the key made a block, the
//! block joined with each pad, and the hashes of whole messages, with the
//! model's SHA-256. The core takes one byte at a time instead.

use crate::sha256::{LONGEST, hash_of};
use dertos_core::hmac;

/// HMAC-SHA-256 of `message` with `key`.
pub fn mac(key: &[u8; 32], message: &[u8]) -> [u8; 32] {
    let mut block = [0; 64];
    block[..32].copy_from_slice(key);
    let inside = hash_of(&[&block.map(|byte| byte ^ 0x36), message]);
    hash_of(&[&block.map(|byte| byte ^ 0x5C), &inside])
}

/// Compares the core with the model on messages of every length up to
/// [`LONGEST`], each with another key, and returns their number, or the
/// name of the function that disagrees.
///
/// # Errors
///
/// `"hmac"` if the core and the model disagree.
pub fn check() -> Result<u32, &'static str> {
    let mut bytes = [0; LONGEST + 32];
    let mut seed = 7_u32;
    for byte in &mut bytes {
        seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        *byte = seed.to_le_bytes()[3];
    }
    let mut cases = 0;
    for length in 0..=LONGEST {
        let key: [u8; 32] = core::array::from_fn(|i| bytes[(length + i) % bytes.len()]);
        let message = &bytes[..length];
        if hmac::hmac(&key, message) != mac(&key, message) {
            return Err("hmac");
        }
        cases += 1;
    }
    Ok(cases)
}

#[cfg(test)]
mod tests {
    use super::*;

    // TESTS: REQ-MAC-001
    #[test]
    fn the_model_gives_the_first_case_of_rfc_4231() {
        let mut key = [0; 32];
        key[..20].fill(0x0B);
        assert_eq!(mac(&key, b"Hi There")[..4], [0xB0, 0x34, 0x4C, 0x61]);
    }

    // TESTS: REQ-MAC-001
    #[test]
    fn the_core_agrees_with_the_model() {
        assert_eq!(check(), Ok(LONGEST as u32 + 1));
    }
}
