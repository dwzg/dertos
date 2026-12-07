//! The checksum of an image.
//!
//! The kernel checks the image of its own code and that of every task
//! before the first task runs, so that a program which has changed in
//! flash does not run (ADR 0022). The checksum is CRC-32C (Castagnoli), as
//! in iSCSI and SCTP: the bits of every byte from the least significant,
//! begun with all ones, and inverted at the end.
//!
//! A checksum is taken one byte at a time, so that the shell can read the
//! bytes however its board lets it: [`NONE`] is the checksum of no bytes,
//! and [`with`] that of some bytes and one more.
//!
//! The memory for the code of the kernel or of a task ends in a trailer of
//! two words, each with its least significant byte first: the number of
//! bytes that the image takes from the start of that memory, and the
//! checksum of those bytes.

/// The polynomial of CRC-32C, its bits in the order in which they are used.
const POLYNOMIAL: u32 = 0x82F6_3B78;

/// The checksum of no bytes.
pub const NONE: u32 = 0;

/// The number of bytes of the trailer.
pub const TRAILER: u32 = 8;

/// What is inverted at the beginning and at the end.
const ONES: u32 = 0xFFFF_FFFF;

/// Divides by the polynomial for one more bit.
fn shift(rest: u32) -> u32 {
    if rest & 1 == 1 {
        (rest >> 1) ^ POLYNOMIAL
    } else {
        rest >> 1
    }
}

/// The checksum of some bytes followed by `byte`, where `sum` is the
/// checksum of those bytes.
///
/// Proven in `proofs/DeRTOS/Proofs/Checksum.lean`.
// IMPLEMENTS: REQ-IMG-001
// IMPLEMENTS: REQ-IMG-002
// IMPLEMENTS: REQ-KRN-001
pub fn with(sum: u32, byte: u8) -> u32 {
    let mut rest = sum ^ ONES ^ byte as u32;
    let mut bit = 0;
    while bit < 8 {
        rest = shift(rest);
        bit += 1;
    }
    rest ^ ONES
}

/// The checksum of `bytes`.
///
/// Proven in `proofs/DeRTOS/Proofs/Checksum.lean`.
// IMPLEMENTS: REQ-IMG-001
// IMPLEMENTS: REQ-KRN-001
pub fn checksum(bytes: &[u8]) -> u32 {
    let mut sum = NONE;
    let mut i = 0;
    while i < bytes.len() {
        sum = with(sum, bytes[i]);
        i += 1;
    }
    sum
}

#[cfg(test)]
mod tests {
    use super::*;

    // TESTS: REQ-IMG-001
    #[test]
    fn the_checksum_is_crc_32c() {
        // The check value that every description of CRC-32C gives.
        assert_eq!(checksum(b"123456789"), 0xE306_9283);
        assert_eq!(checksum(&[]), NONE);
        assert_eq!(checksum(&[0; 32]), 0x8A91_36AA);
        assert_eq!(checksum(&[0xFF; 32]), 0x62A8_AB43);
    }

    // TESTS: REQ-IMG-001
    #[test]
    fn a_checksum_is_taken_byte_by_byte() {
        let bytes = b"an image";
        let sum = bytes.iter().fold(NONE, |sum, byte| with(sum, *byte));
        assert_eq!(sum, checksum(bytes));
    }

    // TESTS: REQ-IMG-002
    #[test]
    fn every_change_of_one_byte_changes_the_checksum() {
        let image = [0x5A; 6];
        for at in 0..image.len() {
            for change in 1..=u8::MAX {
                let mut changed = image;
                changed[at] ^= change;
                assert_ne!(checksum(&changed), checksum(&image));
            }
        }
    }
}
