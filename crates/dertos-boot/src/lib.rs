//! What the first stage of a device checks before it starts the kernel.
//!
//! A system is a kernel image and the image of every task. Whoever
//! releases a system lists its images, each with the place where it is
//! loaded, its length and its SHA-256, and signs the list (ADR 0029). The
//! first stage is the program that runs at reset. It has the key that
//! signatures are checked with, and it starts the kernel only if the list
//! is signed and every image is the one listed: [`check`].
//!
//! Nothing here reads a list before its signature is checked. The list
//! has one length whatever it names, so that the first stage finds it and
//! its signature without reading either.
//!
//! This crate is the part of a first stage that is the same for every
//! processor, and the format of the list, which the build needs as well.
//! It has no unsafe code. Reading flash and entering the kernel are the
//! board's.

#![no_std]
#![forbid(unsafe_code)]

use dertos_core::{lms, sha256};

/// The most images that a list names.
pub const IMAGES: usize = 16;

/// The length of what a list says of one image: where it starts and how
/// many bytes it has, each a number of four bytes with the least
/// significant first, and its SHA-256.
pub const ENTRY: usize = 40;

/// The length of a list: the number of images that it names, in four
/// bytes with the least significant first, and room for [`IMAGES`]
/// entries. What follows the last entry is zero.
pub const LIST: usize = 4 + ENTRY * IMAGES;

/// Why a system is not started.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The list is not signed by the owner of the key.
    Signature,
    /// The list is signed and makes no sense: it names no image or more
    /// than it has room for, or an image where the board has none.
    List,
    /// An image is not the one that the list names.
    Image,
}

/// What a list says of an image that is loaded at `start`.
#[must_use]
pub fn entry(start: u32, image: &[u8]) -> [u8; ENTRY] {
    let mut entry = [0; ENTRY];
    let length = u32::try_from(image.len()).unwrap_or(u32::MAX);
    entry[..4].copy_from_slice(&start.to_le_bytes());
    entry[4..8].copy_from_slice(&length.to_le_bytes());
    entry[8..].copy_from_slice(&sha256::sha256(image));
    entry
}

/// The list that has `entries`, or nothing if they are more than
/// [`IMAGES`].
pub fn list(entries: &[[u8; ENTRY]]) -> Option<[u8; LIST]> {
    let mut list = [0; LIST];
    let (count, room) = list.split_at_mut(4);
    count.copy_from_slice(&u32::try_from(entries.len()).ok()?.to_le_bytes());
    let room = room.as_chunks_mut::<ENTRY>().0;
    for (place, entry) in room.get_mut(..entries.len())?.iter_mut().zip(entries) {
        *place = *entry;
    }
    Some(list)
}

/// The number in the four bytes of `bytes` from `place`.
fn number(bytes: &[u8], place: usize) -> Option<u32> {
    let bytes = bytes.get(place..)?.first_chunk()?;
    Some(u32::from_le_bytes(*bytes))
}

/// Checks a system: `signature` must be the signature of `list` for
/// `key`, and every image that the list names must be what is in flash.
/// `image` gives the bytes of flash from an address and of a length, or
/// nothing if the board has no image there. Returns where the first image
/// starts, which is the kernel.
///
/// # Errors
///
/// The [`Refusal`] that says what is wrong.
// IMPLEMENTS: REQ-BOOT-001
// IMPLEMENTS: REQ-BOOT-002
pub fn check<'a>(
    key: &[u8],
    list: &[u8],
    signature: &[u8],
    image: impl Fn(u32, u32) -> Option<&'a [u8]>,
) -> Result<u32, Refusal> {
    if list.len() != LIST || !lms::verify(key, list, signature) {
        return Err(Refusal::Signature);
    }
    let count = number(list, 0).ok_or(Refusal::List)?;
    let entries = list.get(4..).ok_or(Refusal::List)?.as_chunks::<ENTRY>().0;
    let entries = usize::try_from(count)
        .ok()
        .and_then(|count| entries.get(..count));
    let entries = entries.ok_or(Refusal::List)?;
    for entry in entries {
        let start = number(entry, 0).ok_or(Refusal::List)?;
        let length = number(entry, 4).ok_or(Refusal::List)?;
        let bytes = image(start, length).ok_or(Refusal::List)?;
        if entry.get(8..) != Some(&sha256::sha256(bytes)) {
            return Err(Refusal::Image);
        }
    }
    let first = entries.first().ok_or(Refusal::List)?;
    number(first, 0).ok_or(Refusal::List)
}

#[cfg(test)]
mod tests {
    extern crate std;

    use super::*;
    use dertos_model::lms::Signer;
    use std::vec::Vec;

    const SIGNER: Signer = Signer {
        seed: [0x17; 32],
        name: *b"a key for tests ",
        tree: 5,
    };

    /// Flash with a kernel of 300 bytes at 0x4000 and a task of 100 at
    /// 0x8000.
    fn flash() -> Vec<u8> {
        (0..0x1_0000_u32).map(|i| (i % 251) as u8).collect()
    }

    /// The bytes of `flash` from `start`, as a board gives them.
    fn image<'a>(flash: &'a [u8]) -> impl Fn(u32, u32) -> Option<&'a [u8]> {
        |start, length| flash.get(start as usize..)?.get(..length as usize)
    }

    /// The list of the two images of `flash`, and its signature.
    fn signed(flash: &[u8]) -> ([u8; LIST], [u8; 2348]) {
        let kernel = entry(0x4000, &flash[0x4000..0x4000 + 300]);
        let task = entry(0x8000, &flash[0x8000..0x8000 + 100]);
        let list = list(&[kernel, task]).unwrap();
        let mut signature = [0; 2348];
        SIGNER.sign(3, &[9; 32], &list, &mut signature);
        (list, signature)
    }

    // TESTS: REQ-BOOT-001
    // TESTS: REQ-BOOT-002
    #[test]
    fn a_signed_system_is_started_at_its_first_image() {
        let flash = flash();
        let (list, signature) = signed(&flash);
        let checked = check(&SIGNER.key(), &list, &signature, image(&flash));
        assert_eq!(checked, Ok(0x4000));
    }

    // TESTS: REQ-BOOT-002
    #[test]
    fn a_byte_changed_in_any_image_keeps_the_system_from_starting() {
        let flash = flash();
        let (list, signature) = signed(&flash);
        let key = SIGNER.key();
        for place in [0x4000, 0x4000 + 299, 0x8000, 0x8000 + 99] {
            let mut changed = flash.clone();
            changed[place] ^= 1;
            let checked = check(&key, &list, &signature, image(&changed));
            assert_eq!(checked, Err(Refusal::Image), "{place:#x}");
        }
        // What no image has may change.
        let mut changed = flash.clone();
        changed[0x4000 + 300] ^= 1;
        changed[0x8000 - 1] ^= 1;
        assert_eq!(check(&key, &list, &signature, image(&changed)), Ok(0x4000));
    }

    // TESTS: REQ-BOOT-001
    #[test]
    fn a_list_that_is_changed_after_it_was_signed_is_refused() {
        let flash = flash();
        let (list, signature) = signed(&flash);
        let key = SIGNER.key();
        // The number of images, where one starts, its length, its hash,
        // and what follows the last entry.
        for place in [0, 4, 8, 12, 43, 44, 84, LIST - 1] {
            let mut changed = list;
            changed[place] ^= 1;
            let checked = check(&key, &changed, &signature, image(&flash));
            assert_eq!(checked, Err(Refusal::Signature), "{place}");
        }
        let mut changed = signature;
        changed[2347] ^= 1;
        let checked = check(&key, &list, &changed, image(&flash));
        assert_eq!(checked, Err(Refusal::Signature));
        assert_eq!(
            check(&key, &list[..LIST - 1], &signature, image(&flash)),
            Err(Refusal::Signature)
        );
    }

    // TESTS: REQ-BOOT-001
    #[test]
    fn a_system_signed_with_another_key_is_refused() {
        let flash = flash();
        let (list, signature) = signed(&flash);
        let other = Signer {
            seed: [0x18; 32],
            ..SIGNER
        };
        let checked = check(&other.key(), &list, &signature, image(&flash));
        assert_eq!(checked, Err(Refusal::Signature));
    }

    /// `list`, signed.
    fn sign(list: &[u8; LIST]) -> [u8; 2348] {
        let mut signature = [0; 2348];
        SIGNER.sign(4, &[9; 32], list, &mut signature);
        signature
    }

    // TESTS: REQ-BOOT-002
    #[test]
    fn a_signed_list_that_makes_no_sense_is_refused() {
        let flash = flash();
        let key = SIGNER.key();
        // No image.
        let none = list(&[]).unwrap();
        let checked = check(&key, &none, &sign(&none), image(&flash));
        assert_eq!(checked, Err(Refusal::List));
        // More images than a list has room for.
        let mut many = list(&[entry(0x4000, &flash[0x4000..0x4100])]).unwrap();
        many[0] = IMAGES as u8 + 1;
        let checked = check(&key, &many, &sign(&many), image(&flash));
        assert_eq!(checked, Err(Refusal::List));
        many[..4].copy_from_slice(&u32::MAX.to_le_bytes());
        let checked = check(&key, &many, &sign(&many), image(&flash));
        assert_eq!(checked, Err(Refusal::List));
        // An image where the board has no flash.
        let outside = list(&[entry(0xFFFF, &flash[..2])]).unwrap();
        let checked = check(&key, &outside, &sign(&outside), image(&flash));
        assert_eq!(checked, Err(Refusal::List));
    }

    // TESTS: REQ-BOOT-002
    #[test]
    fn a_list_has_room_for_sixteen_images_and_no_more() {
        let flash = flash();
        let entries: Vec<_> = (0..17).map(|i| entry(0x100 * i, &flash[..8])).collect();
        assert_eq!(list(&entries), None);
        let full = list(&entries[..16]).unwrap();
        assert_eq!(full[..4], [16, 0, 0, 0]);
        assert_eq!(full[LIST - ENTRY..], entries[15]);
        let key = SIGNER.key();
        let flash: Vec<u8> = flash[..8].iter().copied().cycle().take(0x2000).collect();
        // Every image is the same eight bytes, and the first is at zero.
        let checked = check(&key, &full, &sign(&full), image(&flash));
        assert_eq!(checked, Ok(0));
    }
}
