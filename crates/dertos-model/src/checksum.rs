//! The model of the checksum, and the comparison of the core with it.
//!
//! The model states CRC-32C the other way round from the core: the most
//! significant bit first and the polynomial as it is usually written, with
//! the bits of every byte and of the result mirrored. A mistake in one
//! statement is unlikely to be made in the other as well.

use dertos_core::checksum;

/// The polynomial of CRC-32C: x^32 is left out, and the bit of x^31 is the
/// most significant.
const POLYNOMIAL: u32 = 0x1EDC_6F41;

/// The checksum of some bytes followed by `byte`, where `sum` is the
/// checksum of those bytes.
pub fn with(sum: u32, byte: u8) -> u32 {
    let mut rest = !sum.reverse_bits() ^ u32::from(byte.reverse_bits()) << 24;
    for _ in 0..8 {
        let carry = rest >> 31 == 1;
        rest <<= 1;
        if carry {
            rest ^= POLYNOMIAL;
        }
    }
    !rest.reverse_bits()
}

/// The checksum of `bytes`.
pub fn sum(bytes: &[u8]) -> u32 {
    bytes.iter().fold(0, |sum, byte| with(sum, *byte))
}

/// Whether the core and the model agree on the checksum of `bytes`.
pub fn agree(bytes: &[u8]) -> bool {
    checksum::checksum(bytes) == sum(bytes)
}

/// The length of the longest image of [`check`].
pub const LONGEST: usize = 64;

/// Compares the core with the model on images of every length up to
/// [`LONGEST`] and returns their number, or the name of the function that
/// disagrees.
///
/// # Errors
///
/// `"checksum"` if the core and the model disagree on a checksum.
pub fn check() -> Result<u32, &'static str> {
    let mut image = [0; LONGEST];
    let mut seed = 1_u32;
    for byte in &mut image {
        seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        *byte = seed.to_le_bytes()[3];
    }
    let mut cases = 0;
    for length in 0..=LONGEST {
        if !agree(&image[..length]) {
            return Err("checksum");
        }
        cases += 1;
    }
    Ok(cases)
}

#[cfg(test)]
mod tests {
    use super::*;

    // TESTS: REQ-IMG-001
    #[test]
    fn the_model_is_crc_32c() {
        assert_eq!(sum(b"123456789"), 0xE306_9283);
        assert_eq!(sum(&[]), 0);
    }

    // TESTS: REQ-IMG-001
    #[test]
    fn core_agrees_with_model_on_some_images() {
        assert_eq!(check(), Ok(65));
    }
}

#[cfg(kani)]
mod proofs {
    use super::*;

    /// The core and the model agree on one byte more, whatever the checksum
    /// so far and whatever the byte. A checksum is that of no bytes or of
    /// some bytes and one more, so they agree on every checksum.
    // MODEL-CHECKS: REQ-IMG-001
    #[kani::proof]
    #[kani::unwind(9)]
    fn with_agrees_with_model() {
        let (sum, byte) = kani::any();
        assert_eq!(checksum::with(sum, byte), with(sum, byte));
    }

    /// The core and the model agree on the checksum of up to four bytes:
    /// the core takes every byte into the checksum, and in order.
    // MODEL-CHECKS: REQ-IMG-001
    #[kani::proof]
    #[kani::unwind(9)]
    fn checksum_agrees_with_model() {
        let bytes: [u8; 4] = kani::any();
        let length: usize = kani::any();
        kani::assume(length <= bytes.len());
        assert!(agree(&bytes[..length]));
    }
}
