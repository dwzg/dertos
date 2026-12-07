//! SHA-256, the hash of FIPS 180-4.
//!
//! A checksum notices a change that happens; whoever changes an image on
//! purpose writes the checksum that fits. A hash is what a signature
//! stands on: nobody is known to find a second sequence of bytes with the
//! hash of a first.
//!
//! A hash is taken one byte at a time, as a checksum is: [`NONE`] is the
//! hash of no bytes that is not yet finished, [`with`] takes it one byte
//! further, and [`finish`] gives its 32 bytes.
//!
//! The standard cuts the bytes into blocks of 64 and changes eight words
//! with every block. After the last byte follow a one bit, zero bits up to
//! eight bytes before the end of a block, and in those eight bytes the
//! number of bits that were hashed, the most significant byte first.

/// The eight words before the first block: the first 32 bits behind the
/// point of the square roots of the first eight primes.
const INITIAL: [u32; 8] = [
    0x6A09_E667,
    0xBB67_AE85,
    0x3C6E_F372,
    0xA54F_F53A,
    0x510E_527F,
    0x9B05_688C,
    0x1F83_D9AB,
    0x5BE0_CD19,
];

/// One word for each of the 64 rounds: the first 32 bits behind the point
/// of the cube roots of the first 64 primes.
const ROUNDS: [u32; 64] = [
    0x428A_2F98,
    0x7137_4491,
    0xB5C0_FBCF,
    0xE9B5_DBA5,
    0x3956_C25B,
    0x59F1_11F1,
    0x923F_82A4,
    0xAB1C_5ED5,
    0xD807_AA98,
    0x1283_5B01,
    0x2431_85BE,
    0x550C_7DC3,
    0x72BE_5D74,
    0x80DE_B1FE,
    0x9BDC_06A7,
    0xC19B_F174,
    0xE49B_69C1,
    0xEFBE_4786,
    0x0FC1_9DC6,
    0x240C_A1CC,
    0x2DE9_2C6F,
    0x4A74_84AA,
    0x5CB0_A9DC,
    0x76F9_88DA,
    0x983E_5152,
    0xA831_C66D,
    0xB003_27C8,
    0xBF59_7FC7,
    0xC6E0_0BF3,
    0xD5A7_9147,
    0x06CA_6351,
    0x1429_2967,
    0x27B7_0A85,
    0x2E1B_2138,
    0x4D2C_6DFC,
    0x5338_0D13,
    0x650A_7354,
    0x766A_0ABB,
    0x81C2_C92E,
    0x9272_2C85,
    0xA2BF_E8A1,
    0xA81A_664B,
    0xC24B_8B70,
    0xC76C_51A3,
    0xD192_E819,
    0xD699_0624,
    0xF40E_3585,
    0x106A_A070,
    0x19A4_C116,
    0x1E37_6C08,
    0x2748_774C,
    0x34B0_BCB5,
    0x391C_0CB3,
    0x4ED8_AA4A,
    0x5B9C_CA4F,
    0x682E_6FF3,
    0x748F_82EE,
    0x78A5_636F,
    0x84C8_7814,
    0x8CC7_0208,
    0x90BE_FFFA,
    0xA450_6CEB,
    0xBEF9_A3F7,
    0xC671_78F2,
];

/// A hash that is not yet finished.
#[derive(Clone, Copy)]
pub struct Hash {
    /// What the full blocks so far have made of the eight words.
    state: [u32; 8],
    /// The bytes since the last full block, at the start; the rest is of
    /// no account.
    block: [u8; 64],
    /// The number of bytes so far.
    length: u64,
}

/// The hash of no bytes, not yet finished.
pub const NONE: Hash = Hash {
    state: INITIAL,
    block: [0; 64],
    length: 0,
};

/// The function that the standard calls σ0.
fn small0(x: u32) -> u32 {
    x.rotate_right(7) ^ x.rotate_right(18) ^ (x >> 3)
}

/// The function that the standard calls σ1.
fn small1(x: u32) -> u32 {
    x.rotate_right(17) ^ x.rotate_right(19) ^ (x >> 10)
}

/// The function that the standard calls Σ0.
fn big0(x: u32) -> u32 {
    x.rotate_right(2) ^ x.rotate_right(13) ^ x.rotate_right(22)
}

/// The function that the standard calls Σ1.
fn big1(x: u32) -> u32 {
    x.rotate_right(6) ^ x.rotate_right(11) ^ x.rotate_right(25)
}

/// Every bit from `y` where the bit of `x` is set, and from `z` elsewhere.
fn choose(x: u32, y: u32, z: u32) -> u32 {
    (x & y) ^ (!x & z)
}

/// Every bit as most of `x`, `y` and `z` have it.
fn majority(x: u32, y: u32, z: u32) -> u32 {
    (x & y) ^ (x & z) ^ (y & z)
}

/// Word `t` of a block: four bytes, the most significant first.
fn word(block: &[u8; 64], t: usize) -> u32 {
    let first = 4 * t;
    (block[first] as u32) << 24
        | (block[first + 1] as u32) << 16
        | (block[first + 2] as u32) << 8
        | block[first + 3] as u32
}

/// The 64 words that the rounds take from a block: its own sixteen, and
/// each further one from four before it.
fn schedule(block: &[u8; 64]) -> [u32; 64] {
    let mut words = [0; 64];
    let mut t = 0;
    while t < 16 {
        words[t] = word(block, t);
        t += 1;
    }
    while t < 64 {
        words[t] = small1(words[t - 2])
            .wrapping_add(words[t - 7])
            .wrapping_add(small0(words[t - 15]))
            .wrapping_add(words[t - 16]);
        t += 1;
    }
    words
}

/// One round: what the eight words become with one word of the schedule
/// and the word of the round.
fn round(v: [u32; 8], constant: u32, scheduled: u32) -> [u32; 8] {
    let first = v[7]
        .wrapping_add(big1(v[4]))
        .wrapping_add(choose(v[4], v[5], v[6]))
        .wrapping_add(constant)
        .wrapping_add(scheduled);
    let second = big0(v[0]).wrapping_add(majority(v[0], v[1], v[2]));
    [
        first.wrapping_add(second),
        v[0],
        v[1],
        v[2],
        v[3].wrapping_add(first),
        v[4],
        v[5],
        v[6],
    ]
}

/// What a block makes of the eight words.
fn compress(state: [u32; 8], block: &[u8; 64]) -> [u32; 8] {
    let words = schedule(block);
    let mut v = state;
    let mut t = 0;
    while t < 64 {
        v = round(v, ROUNDS[t], words[t]);
        t += 1;
    }
    [
        state[0].wrapping_add(v[0]),
        state[1].wrapping_add(v[1]),
        state[2].wrapping_add(v[2]),
        state[3].wrapping_add(v[3]),
        state[4].wrapping_add(v[4]),
        state[5].wrapping_add(v[5]),
        state[6].wrapping_add(v[6]),
        state[7].wrapping_add(v[7]),
    ]
}

/// The hash, not yet finished, of some bytes followed by `byte`, where
/// `hash` is that of those bytes.
///
/// Proven in `proofs/DeRTOS/Proofs/Sha256.lean`.
// IMPLEMENTS: REQ-SHA-001
// IMPLEMENTS: REQ-KRN-001
pub fn with(hash: Hash, byte: u8) -> Hash {
    let place = (hash.length % 64) as usize;
    let mut block = hash.block;
    block[place] = byte;
    let state = if place == 63 {
        compress(hash.state, &block)
    } else {
        hash.state
    };
    Hash {
        state,
        block,
        length: hash.length.wrapping_add(1),
    }
}

/// The hash of the bytes that `hash` has taken. It is SHA-256 of them if
/// they are fewer than 2^61, which is as far as the standard goes.
///
/// Proven in `proofs/DeRTOS/Proofs/Sha256.lean`.
// IMPLEMENTS: REQ-SHA-001
// IMPLEMENTS: REQ-KRN-001
pub fn finish(hash: Hash) -> [u8; 32] {
    let bits = hash.length << 3;
    let mut padded = with(hash, 0x80);
    while padded.length % 64 != 56 {
        padded = with(padded, 0);
    }
    let mut i = 0;
    while i < 8 {
        padded = with(padded, (bits >> (56 - 8 * i)) as u8);
        i += 1;
    }
    let mut bytes = [0; 32];
    let mut i = 0;
    while i < 32 {
        bytes[i] = (padded.state[i / 4] >> (24 - 8 * (i % 4))) as u8;
        i += 1;
    }
    bytes
}

/// SHA-256 of `bytes`.
///
/// Proven in `proofs/DeRTOS/Proofs/Sha256.lean`.
// IMPLEMENTS: REQ-SHA-001
// IMPLEMENTS: REQ-KRN-001
pub fn sha256(bytes: &[u8]) -> [u8; 32] {
    let mut hash = NONE;
    let mut i = 0;
    while i < bytes.len() {
        hash = with(hash, bytes[i]);
        i += 1;
    }
    finish(hash)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The hash that `written` is, in the usual hexadecimal digits.
    fn hash(written: &str) -> [u8; 32] {
        let digit = |at: usize| (written.as_bytes()[at] as char).to_digit(16).unwrap() as u8;
        core::array::from_fn(|i| digit(2 * i) << 4 | digit(2 * i + 1))
    }

    // TESTS: REQ-SHA-001
    #[test]
    fn the_examples_of_the_standard_have_their_hashes() {
        assert_eq!(
            sha256(b"abc"),
            hash("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
        );
        assert_eq!(
            sha256(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
            hash("248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1")
        );
    }

    // TESTS: REQ-SHA-001
    #[test]
    fn no_bytes_have_a_hash() {
        assert_eq!(
            sha256(b""),
            hash("e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
        );
    }

    // TESTS: REQ-SHA-001
    #[test]
    fn the_padding_takes_a_block_of_its_own_when_the_last_one_is_too_full() {
        // 55 bytes leave room for the padding, 56 do not, and 64 fill a
        // block exactly.
        assert_eq!(
            sha256(&[b'a'; 55]),
            hash("9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318")
        );
        assert_eq!(
            sha256(&[b'a'; 56]),
            hash("b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a")
        );
        assert_eq!(
            sha256(&[b'a'; 64]),
            hash("ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb")
        );
    }
}
