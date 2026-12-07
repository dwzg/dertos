//! The model of SHA-256, and the comparison of the core with it.
//!
//! The model states SHA-256 the other way round from the core, where it
//! can. It takes a message as a whole: the message, its padding, and then
//! block after block. Its constants are not written down but computed from
//! what the standard says they are, the roots of the first primes. It keeps
//! sixteen words of the schedule instead of 64, and it writes the two
//! functions that choose bits in their other usual form. A mistake in one
//! statement is unlikely to be made in the other as well.
//!
//! The two are compared by running them, on the development machine and on
//! every board. Kani does not compare them: it did not finish with one
//! block in ten minutes.

use dertos_core::sha256;

/// The first 64 primes.
const fn primes() -> [u64; 64] {
    let mut primes = [0; 64];
    let mut found = 0;
    let mut candidate = 2;
    while found < 64 {
        let mut divisor = 2;
        while candidate % divisor != 0 {
            divisor += 1;
        }
        if divisor == candidate {
            primes[found] = candidate;
            found += 1;
        }
        candidate += 1;
    }
    primes
}

/// The first 32 bits behind the point of the root of `prime`: the largest
/// `x` with `x^power <= prime * 2^(32 * power)`, less its bits before the
/// point.
const fn root(prime: u64, power: u32) -> u32 {
    let scaled = (prime as u128) << (32 * power);
    let mut x: u128 = 0;
    let mut bit = 36;
    while bit > 0 {
        bit -= 1;
        let larger = x | 1 << bit;
        if larger.pow(power) <= scaled {
            x = larger;
        }
    }
    x as u32
}

/// The eight words before the first block: of the square roots of the
/// first eight primes.
const INITIAL: [u32; 8] = {
    let primes = primes();
    let mut words = [0; 8];
    let mut i = 0;
    while i < 8 {
        words[i] = root(primes[i], 2);
        i += 1;
    }
    words
};

/// One word for each round: of the cube roots of the first 64 primes.
const ROUNDS: [u32; 64] = {
    let primes = primes();
    let mut words = [0; 64];
    let mut i = 0;
    while i < 64 {
        words[i] = root(primes[i], 3);
        i += 1;
    }
    words
};

/// What a block makes of the eight words.
fn compress(state: [u32; 8], block: &[u8; 64]) -> [u32; 8] {
    // The last sixteen words of the schedule: word `t` is at `t % 16`.
    let mut recent = [0_u32; 16];
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = state;
    for (t, constant) in ROUNDS.iter().enumerate() {
        let word = if let Some(bytes) = block.as_chunks().0.get(t) {
            u32::from_be_bytes(*bytes)
        } else {
            let before = |back: usize| recent[(t - back) % 16];
            let small0 = before(15).rotate_right(7) ^ before(15).rotate_right(18) ^ before(15) >> 3;
            let small1 = before(2).rotate_right(17) ^ before(2).rotate_right(19) ^ before(2) >> 10;
            before(16)
                .wrapping_add(small0)
                .wrapping_add(before(7))
                .wrapping_add(small1)
        };
        recent[t % 16] = word;
        let big1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let choose = g ^ (e & (f ^ g));
        let first = h
            .wrapping_add(big1)
            .wrapping_add(choose)
            .wrapping_add(*constant)
            .wrapping_add(word);
        let big0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let majority = (a & b) | (c & (a | b));
        let second = big0.wrapping_add(majority);
        (h, g, f, e) = (g, f, e, d.wrapping_add(first));
        (d, c, b, a) = (c, b, a, first.wrapping_add(second));
    }
    let after = [a, b, c, d, e, f, g, h];
    core::array::from_fn(|i| state[i].wrapping_add(after[i]))
}

/// SHA-256 of `message`.
pub fn hash(message: &[u8]) -> [u8; 32] {
    hash_of(&[message])
}

/// SHA-256 of the message that `parts` are, one after the other.
pub fn hash_of(parts: &[&[u8]]) -> [u8; 32] {
    let length: usize = parts.iter().map(|part| part.len()).sum();
    let bits = length as u64 * 8;
    let zeros = (119 - length % 64) % 64;
    let mut padded = parts
        .iter()
        .flat_map(|part| part.iter().copied())
        .chain([0x80])
        .chain(core::iter::repeat_n(0, zeros))
        .chain(bits.to_be_bytes());
    let mut state = INITIAL;
    while let Some(first) = padded.next() {
        let mut block = [first; 64];
        for (byte, next) in block.iter_mut().skip(1).zip(&mut padded) {
            *byte = next;
        }
        state = compress(state, &block);
    }
    let mut hash = [0; 32];
    for (bytes, word) in hash.as_chunks_mut().0.iter_mut().zip(state) {
        *bytes = word.to_be_bytes();
    }
    hash
}

/// Whether the core and the model agree on the hash of `message`.
pub fn agree(message: &[u8]) -> bool {
    sha256::sha256(message) == hash(message)
}

/// The length of the longest message of [`check`]: three blocks, so that
/// every place at which a message can end in a block is met, also after a
/// first block.
pub const LONGEST: usize = 192;

/// Compares the core with the model on messages of every length up to
/// [`LONGEST`] and returns their number, or the name of the function that
/// disagrees.
///
/// # Errors
///
/// `"sha256"` if the core and the model disagree on a hash.
pub fn check() -> Result<u32, &'static str> {
    let mut message = [0; LONGEST];
    let mut seed = 1_u32;
    for byte in &mut message {
        seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        *byte = seed.to_le_bytes()[3];
    }
    let mut cases = 0;
    for length in 0..=LONGEST {
        if !agree(&message[..length]) {
            return Err("sha256");
        }
        cases += 1;
    }
    Ok(cases)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The hash that `written` is, in the usual hexadecimal digits.
    fn written(written: &str) -> [u8; 32] {
        let digit = |at: usize| (written.as_bytes()[at] as char).to_digit(16).unwrap() as u8;
        core::array::from_fn(|i| digit(2 * i) << 4 | digit(2 * i + 1))
    }

    // TESTS: REQ-SHA-001
    #[test]
    fn the_constants_are_the_roots_of_the_first_primes() {
        assert_eq!(primes()[..8], [2, 3, 5, 7, 11, 13, 17, 19]);
        assert_eq!(primes()[63], 311);
        assert_eq!(INITIAL[0], 0x6A09_E667);
        assert_eq!(INITIAL[7], 0x5BE0_CD19);
        assert_eq!(ROUNDS[0], 0x428A_2F98);
        assert_eq!(ROUNDS[63], 0xC671_78F2);
    }

    // TESTS: REQ-SHA-001
    #[test]
    fn the_model_is_sha_256() {
        assert_eq!(
            hash(b"abc"),
            written("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
        );
        assert_eq!(
            hash(b""),
            written("e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
        );
        assert_eq!(
            hash(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
            written("248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1")
        );
    }

    // TESTS: REQ-SHA-001
    #[test]
    fn a_million_bytes_have_the_hash_of_the_standard_in_the_core_and_in_the_model() {
        static MILLION: [u8; 1_000_000] = [b'a'; 1_000_000];
        let expected = written("cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0");
        assert_eq!(hash(&MILLION), expected);
        assert_eq!(sha256::sha256(&MILLION), expected);
    }

    // TESTS: REQ-SHA-001
    #[test]
    fn core_agrees_with_model_on_messages_of_every_length_up_to_three_blocks() {
        assert_eq!(check(), Ok(193));
    }
}
