//! The model of LMS signatures (RFC 8554).
//!
//! The core checks a signature (`dertos_core::lms`). This module states
//! the same scheme a second time, on the model's own SHA-256 and in its own
//! style, and from both sides:
//!
//! - [`top`] is the check, as far as it computes: the top of the tree that
//!   a signature gives for a message. The core must accept a signature for
//!   the key that has this top, and for no other. This runs on every
//!   target ([`check`]).
//! - [`Signer`] makes keys and signatures, which nothing in the core can.
//!   The core must accept what it signs and nothing that differs from it
//!   in a bit. That it signs as the RFC says is tested with the RFC's own
//!   example, of which it must give the key and, byte for byte, the
//!   signature.
//!
//! A private key is a seed, from which every value is derived that a
//! signature shows (appendix A of the RFC). It is for tests and for the
//! tool that signs a system; no device holds one.

use crate::sha256::hash_of;
use dertos_core::lms::verify;

/// The type of the one-time signatures: LMOTS_SHA256_N32_W4.
const ONE_TIME: u32 = 3;

/// The number of chains of a one-time signature.
const CHAINS: usize = 67;

/// The length of a signature without the hashes for the levels of its
/// tree.
const WITHOUT_PATH: usize = 12 + 32 * (CHAINS + 1);

/// The step of each chain at which a signature of what hashes to `hashed`
/// shows a value: the digits of the hash, and those of what they lack of
/// fifteen in sum.
fn steps(hashed: &[u8; 32]) -> impl Iterator<Item = u8> {
    let digits = hashed.iter().flat_map(|byte| [byte >> 4, byte & 15]);
    let lacking: u16 = digits.clone().map(|digit| u16::from(15 - digit)).sum();
    let of_sum = (lacking << 4).to_be_bytes();
    let of_sum = of_sum.into_iter().flat_map(|byte| [byte >> 4, byte & 15]);
    digits.chain(of_sum).take(CHAINS)
}

/// `value` taken along a chain, from step `from` to step `to`. `of` is the
/// name of the key, the number of the leaf and that of the chain.
fn along(of: [&[u8]; 3], from: u8, to: u8, value: [u8; 32]) -> [u8; 32] {
    (from..to).fold(value, |value, step| {
        hash_of(&[of[0], of[1], of[2], &[step], &value])
    })
}

/// The top of the tree that `signature` gives for `message` and a key
/// named `name`: a signature is valid for the key that has this top
/// (algorithms 4b and 6a of the RFC).
///
/// # Panics
///
/// If `signature` is shorter than a signature for a tree without levels.
pub fn top(name: &[u8], message: &[u8], signature: &[u8]) -> [u8; 32] {
    let (head, rest) = signature.split_at(40);
    let (values, rest) = rest.split_at(32 * CHAINS);
    let (leaf, random) = (&head[..4], &head[8..]);
    let levels = rest[4..].as_chunks::<32>().0;
    let hashed = hash_of(&[name, leaf, &[0x81; 2], random, message]);
    let mut ends = [[0; 32]; CHAINS];
    let shown = values.as_chunks::<32>().0.iter().zip(steps(&hashed));
    for ((end, chain), (value, step)) in ends.iter_mut().zip(0_u16..).zip(shown) {
        *end = along([name, leaf, &chain.to_be_bytes()], step, 15, *value);
    }
    let one_time = hash_of(&[name, leaf, &[0x80; 2], ends.as_flattened()]);
    let leaf = leaf
        .iter()
        .fold(0, |number, byte| number << 8 | u32::from(*byte));
    let node = (1 << levels.len()) + leaf;
    let start = hash_of(&[name, &node.to_be_bytes(), &[0x82; 2], &one_time]);
    levels.iter().zip(0..).fold(start, |below, (other, level)| {
        let node = node >> level;
        let above = (node / 2).to_be_bytes();
        let (left, right) = if node % 2 == 1 {
            (other, &below)
        } else {
            (&below, other)
        };
        hash_of(&[name, &above, &[0x83; 2], left, right])
    })
}

/// A private key.
#[derive(Clone, Copy)]
pub struct Signer {
    /// What every value of a signature is derived from.
    pub seed: [u8; 32],
    /// The name of the key, which is public.
    pub name: [u8; 16],
    /// The type of the tree: 5 to 9, for a height of 5 to 25.
    pub tree: u32,
}

impl Signer {
    /// The height of the tree.
    fn height(&self) -> u32 {
        5 * (self.tree - 4)
    }

    /// The number of leaves of the tree, and so of messages that the key
    /// can sign.
    pub fn leaves(&self) -> u32 {
        1 << self.height()
    }

    /// The length of a signature.
    pub fn length(&self) -> usize {
        WITHOUT_PATH + 32 * self.height() as usize
    }

    /// The value at step `step` of chain `chain` of leaf `leaf`.
    fn value(&self, leaf: u32, chain: u16, step: u8) -> [u8; 32] {
        let of = [&self.name[..], &leaf.to_be_bytes(), &chain.to_be_bytes()];
        let start = hash_of(&[of[0], of[1], of[2], &[0xFF], &self.seed]);
        along(of, 0, step, start)
    }

    /// The value of node `node` of the tree. The top is node one, the two
    /// below a node have twice its number and one more, and the last row
    /// is the leaves.
    fn node(&self, node: u32) -> [u8; 32] {
        let of = [&self.name[..], &node.to_be_bytes()];
        if let Some(leaf) = node.checked_sub(self.leaves()) {
            let mut ends = [[0; 32]; CHAINS];
            for (chain, end) in (0..).zip(&mut ends) {
                *end = self.value(leaf, chain, 15);
            }
            let of_leaf = [&self.name[..], &leaf.to_be_bytes()];
            let one_time = hash_of(&[of_leaf[0], of_leaf[1], &[0x80; 2], ends.as_flattened()]);
            hash_of(&[of[0], of[1], &[0x82; 2], &one_time])
        } else {
            let below = [self.node(2 * node), self.node(2 * node + 1)];
            hash_of(&[of[0], of[1], &[0x83; 2], below.as_flattened()])
        }
    }

    /// The public key.
    pub fn key(&self) -> [u8; 56] {
        let mut key = [0; 56];
        key[..4].copy_from_slice(&self.tree.to_be_bytes());
        key[4..8].copy_from_slice(&ONE_TIME.to_be_bytes());
        key[8..24].copy_from_slice(&self.name);
        key[24..].copy_from_slice(&self.node(1));
        key
    }

    /// Writes the signature of `message` with leaf `leaf` to the first
    /// [`Signer::length`] bytes of `signature`. `random` makes two
    /// signatures of one message differ.
    ///
    /// A leaf signs once. Whoever sees two signatures of one leaf can sign
    /// other messages.
    ///
    /// # Panics
    ///
    /// If the tree has no such leaf, or `signature` is too short.
    pub fn sign(&self, leaf: u32, random: &[u8; 32], message: &[u8], signature: &mut [u8]) {
        assert!(leaf < self.leaves(), "the tree has no such leaf");
        let of = [&self.name[..], &leaf.to_be_bytes()];
        let hashed = hash_of(&[of[0], of[1], &[0x81; 2], random, message]);
        let (head, rest) = signature[..self.length()].split_at_mut(40);
        let (values, rest) = rest.split_at_mut(32 * CHAINS);
        let (tree, levels) = rest.split_at_mut(4);
        head[..4].copy_from_slice(&leaf.to_be_bytes());
        head[4..8].copy_from_slice(&ONE_TIME.to_be_bytes());
        head[8..].copy_from_slice(random);
        let values = values.as_chunks_mut().0.iter_mut().zip(0..);
        for ((value, chain), step) in values.zip(steps(&hashed)) {
            *value = self.value(leaf, chain, step);
        }
        tree.copy_from_slice(&self.tree.to_be_bytes());
        for (other, level) in levels.as_chunks_mut().0.iter_mut().zip(0..) {
            *other = self.node(((self.leaves() + leaf) >> level) ^ 1);
        }
    }
}

/// Whether the core refuses a signature when one bit is changed. `parts`
/// are the key, the message and the signature, and the bit is in the byte
/// at `place` of part `part`.
fn refused(parts: &mut [&mut [u8]; 3], part: usize, place: usize) -> bool {
    parts[part][place] ^= 1;
    let accepted = verify(parts[0], parts[1], parts[2]);
    parts[part][place] ^= 1;
    !accepted
}

/// For a tree of each height: takes some bytes for a message and for a
/// signature of the form that the core asks for, has the model compute the
/// top of the tree that they give, and has the core check the signature
/// for the key with that top, and then with one bit changed in the key, in
/// the message and in the signature. Returns the number of signatures
/// checked, or the name of the function that disagrees.
///
/// # Errors
///
/// `"lms::verify"` if the core refuses a signature that is valid by the
/// model, or accepts one that is not.
pub fn check() -> Result<u32, &'static str> {
    let mut bytes = [0; 56 + 100 + WITHOUT_PATH + 32 * 25];
    let mut seed = 1_u32;
    for byte in &mut bytes {
        seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        *byte = seed.to_le_bytes()[3];
    }
    let (key, rest) = bytes.split_at_mut(56);
    let (message, signature) = rest.split_at_mut(100);
    let mut cases = 0;
    for (tree, height) in [(5_u32, 5), (6, 10), (7, 15), (8, 20), (9, 25)] {
        let signature = &mut signature[..WITHOUT_PATH + 32 * height];
        // The form: the two types, and a leaf that every tree has. Its
        // number is that of the type, to have a different one each time.
        signature[..4].copy_from_slice(&tree.to_be_bytes());
        signature[4..8].copy_from_slice(&ONE_TIME.to_be_bytes());
        signature[WITHOUT_PATH - 4..WITHOUT_PATH].copy_from_slice(&tree.to_be_bytes());
        key[..4].copy_from_slice(&tree.to_be_bytes());
        key[4..8].copy_from_slice(&ONE_TIME.to_be_bytes());
        let top = top(&key[8..24], message, signature);
        key[24..].copy_from_slice(&top);
        let last = signature.len() - 1;
        let mut parts = [&mut *key, &mut *message, signature];
        if !verify(parts[0], parts[1], parts[2]) {
            return Err("lms::verify");
        }
        // The type of the one-time signatures and the top of the tree in
        // the key, the message, and in the signature its type and the
        // hash for the last level.
        for (part, place) in [(0, 7), (0, 55), (1, 0), (2, 7), (2, last)] {
            if !refused(&mut parts, part, place) {
                return Err("lms::verify");
            }
        }
        cases += 6;
    }
    Ok(cases)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sha256::hash;

    /// The key that the tests sign with: a tree of the least height.
    const CHECKED: Signer = Signer {
        seed: [0x5E; 32],
        name: *b"DeRTOS self-test",
        tree: 5,
    };

    /// The leaf that most tests sign with.
    const LEAF: u32 = 21;

    /// The bytes that `written` is, in hexadecimal digits.
    fn bytes<const N: usize>(written: &str) -> [u8; N] {
        let digit = |at: usize| (written.as_bytes()[at] as char).to_digit(16).unwrap() as u8;
        core::array::from_fn(|i| digit(2 * i) << 4 | digit(2 * i + 1))
    }

    // TESTS: REQ-LMS-001
    #[test]
    fn the_core_checks_what_the_model_says_is_valid_for_every_height() {
        assert_eq!(check(), Ok(30));
    }

    // Test Case 2 of RFC 8554, appendix F: its first tree, of height ten,
    // signs the key of its second tree with leaf three. The signature is
    // 2508 bytes, of which this test knows the random bytes and the hash.
    // The tests of the core have all of it.
    // TESTS: REQ-LMS-001
    #[test]
    fn the_model_signs_as_the_rfc_does_and_the_core_accepts_it() {
        let signer = Signer {
            seed: bytes("558b8966c48ae9cb898b423c83443aae014a72f1b1ab5cc85cf1d892903b5439"),
            name: bytes("d08fabd4a2091ff0a8cb4ed834e74534"),
            tree: 6,
        };
        let key: [u8; 56] = bytes(concat!(
            "0000000600000003d08fabd4a2091ff0a8cb4ed834e74534",
            "32a58885cd9ba0431235466bff9651c6c92124404d45fa53cf161c28f1ad5a8e"
        ));
        let message: [u8; 56] = bytes(concat!(
            "0000000500000004215f83b7ccb9acbcd08db97b0d04dc2b",
            "a1cd035833e0e90059603f26e07ad2aad152338e7a5e5984bcd5f7bb4eba40b7"
        ));
        let random = bytes("3d46bee8660f8f215d3f96408a7a64cf1c4da02b63a55f62c666ef5707a914ce");
        assert_eq!(signer.key(), key);
        let mut signature = [0; 2508];
        signer.sign(3, &random, &message, &mut signature);
        assert_eq!(
            hash(&signature),
            bytes::<32>("7e3c3836d68274c43edaaaac98a51d2109ae7fd05704555636006a38f0b602d4")
        );
        assert_eq!(top(&signer.name, &message, &signature), key[24..]);
        assert!(verify(&key, &message, &signature));
        assert!(!verify(&key, &message[..55], &signature));
    }

    // TESTS: REQ-LMS-001
    #[test]
    fn the_core_accepts_the_signature_of_every_leaf_it_looks_at() {
        let key = CHECKED.key();
        for (leaf, length) in [(0, 0), (1, 1), (14, 55), (31, 200)] {
            let message = [leaf as u8; 200];
            let mut signature = [0; 2348];
            CHECKED.sign(leaf, &[leaf as u8; 32], &message[..length], &mut signature);
            assert_eq!(
                top(&CHECKED.name, &message[..length], &signature),
                key[24..]
            );
            assert!(verify(&key, &message[..length], &signature), "{leaf}");
        }
    }

    // TESTS: REQ-LMS-001
    #[test]
    fn a_bit_changed_anywhere_in_a_part_of_a_signature_makes_it_none() {
        let key = CHECKED.key();
        let mut signature = [0; 2348];
        CHECKED.sign(LEAF, &[7; 32], b"message", &mut signature);
        for place in [
            0, 3, 4, 7, 8, 39, 40, 71, 2183, 2184, 2187, 2188, 2219, 2347,
        ] {
            for bit in 0..8 {
                let mut changed = signature;
                changed[place] ^= 1 << bit;
                assert!(!verify(&key, b"message", &changed), "{place} {bit}");
            }
        }
    }

    // TESTS: REQ-LMS-001
    #[test]
    fn a_signature_is_of_one_message_and_one_key_only() {
        let key = CHECKED.key();
        let mut signature = [0; 2348];
        CHECKED.sign(LEAF, &[7; 32], b"message", &mut signature);
        assert!(verify(&key, b"message", &signature));
        assert!(!verify(&key, b"messagf", &signature));
        assert!(!verify(&key, b"message ", &signature));
        assert!(!verify(&key, b"", &signature));
        let other = Signer {
            seed: [0x5F; 32],
            ..CHECKED
        };
        assert!(!verify(&other.key(), b"message", &signature));
        for place in 0..56 {
            let mut changed = key;
            changed[place] ^= 0x10;
            assert!(!verify(&changed, b"message", &signature), "{place}");
        }
    }

    // TESTS: REQ-LMS-001
    // TESTS: REQ-KRN-001
    #[test]
    fn a_signature_cut_short_or_made_longer_is_refused() {
        let key = CHECKED.key();
        let mut signature = [0; 2380];
        CHECKED.sign(LEAF, &[7; 32], b"message", &mut signature);
        assert!(verify(&key, b"message", &signature[..2348]));
        assert!(!verify(&key, b"message", &signature[..2347]));
        assert!(!verify(&key, b"message", &signature[..2316]));
        assert!(!verify(&key, b"message", &signature));
        assert!(!verify(&key[..55], b"message", &signature[..2348]));
    }
}
