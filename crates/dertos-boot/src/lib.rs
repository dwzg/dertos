//! What the first stage of a device checks before it starts the kernel,
//! and which system it starts.
//!
//! A system is a kernel image and the image of every task. Whoever
//! releases a system lists its images, each with the place where it is
//! loaded, its length and its SHA-256, gives the list a version, and signs
//! it (ADR 0029). The first stage is the program that runs at reset. It
//! has the key that signatures are checked with, and it starts the kernel
//! only if the list is signed and every image is the one listed:
//! [`check`].
//!
//! Nothing here reads a list before its signature is checked. The list
//! has one length whatever it names, so that the first stage finds it and
//! its signature without reading either.
//!
//! A device has two places for a system (ADR 0030). The first stage
//! checks both, and the proven decision of the core says which of them
//! starts, from the versions and from a few words in flash ([`Words`]):
//! [`start`].
//!
//! This crate is the part of a first stage that is the same for every
//! processor, and the format of the list, which the build needs as well.
//! It has no unsafe code. Reading flash and entering the kernel are the
//! board's.

#![no_std]
#![forbid(unsafe_code)]

pub mod pages;

use dertos_core::update::{self, Slot};
pub use dertos_core::update::{Kept, Said};
use dertos_core::{lms, sha256};

/// The most images that a list names.
pub const IMAGES: usize = 16;

/// The length of what a list says of one image: where it starts and how
/// many bytes it has, each a number of four bytes with the least
/// significant first, and its SHA-256.
pub const ENTRY: usize = 40;

/// The length of what a list says before its entries: the number of
/// images that it names and the version of the system, each in four bytes
/// with the least significant first.
const HEAD: usize = 8;

/// The length of a list: its head and room for [`IMAGES`] entries. What
/// follows the last entry is zero.
pub const LIST: usize = HEAD + ENTRY * IMAGES;

/// Why a system is not started.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The list is not signed by the owner of the key.
    Signature,
    /// The list is signed and makes no sense: it names no image or more
    /// than it has room for, or an image where the place has none.
    List,
    /// An image is not the one that the list names.
    Image,
    /// The system is signed and whole, and older than what may start.
    Old,
}

/// A system that a place holds: signed, and every image the one listed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Found {
    /// Its version.
    pub version: u32,
    /// Where its first image starts, which is the kernel.
    pub start: u32,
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

/// The list of a system of version `version` that has `entries`, or
/// nothing if they are more than [`IMAGES`].
pub fn list(version: u32, entries: &[[u8; ENTRY]]) -> Option<[u8; LIST]> {
    let mut list = [0; LIST];
    let (head, room) = list.split_at_mut(HEAD);
    let (count, of) = head.split_at_mut(4);
    count.copy_from_slice(&u32::try_from(entries.len()).ok()?.to_le_bytes());
    of.copy_from_slice(&version.to_le_bytes());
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

/// Checks the system in a place: `signature` must be the signature of
/// `list` for `key`, and every image that the list names must be what is
/// in flash. `image` gives the bytes of flash from an address and of a
/// length, or nothing if they do not lie in the flash of the place.
/// Returns the system that the place holds.
///
/// # Errors
///
/// The [`Refusal`] that says why the place holds none.
// IMPLEMENTS: REQ-BOOT-001
// IMPLEMENTS: REQ-BOOT-002
pub fn check<'a>(
    key: &[u8],
    list: &[u8],
    signature: &[u8],
    image: impl Fn(u32, u32) -> Option<&'a [u8]>,
) -> Result<Found, Refusal> {
    if list.len() != LIST || !lms::verify(key, list, signature) {
        return Err(Refusal::Signature);
    }
    let count = number(list, 0).ok_or(Refusal::List)?;
    let version = number(list, 4).ok_or(Refusal::List)?;
    let entries = list.get(HEAD..).ok_or(Refusal::List)?;
    let entries = entries.as_chunks::<ENTRY>().0;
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
    let start = number(first, 0).ok_or(Refusal::List)?;
    Ok(Found { version, start })
}

/// The words in flash through which a first stage and the systems that
/// it starts tell each other of updates, and in which the first stage
/// keeps what it must not forget.
pub trait Words {
    /// What the first stage keeps, the same at every start until it keeps
    /// something else. Nothing else can write it.
    fn kept(&mut self) -> Kept;

    /// What the system that ran has left.
    fn said(&self) -> Said;

    /// Takes back what the system has left, and leaves it the version
    /// that is on trial from now on, or zero.
    fn tell(&mut self, trial: u32);

    /// Replaces what the first stage keeps: as a whole, or not at all if
    /// the power fails. Called once at every start, last of all, so that a
    /// board can give the start a number here (`pages::keep`).
    fn keep(&mut self, kept: Kept);
}

/// What a first stage does at a start, when `first` and `second` are what
/// [`check`] has found in the two places: it decides as the core says
/// (`update::start`), takes back what the system that ran has left, and
/// only then replaces what it keeps. So a version is called good only by
/// a system that ran after its trial began (ADR 0030). Returns where the
/// kernel of the system that starts is.
///
/// # Errors
///
/// No system starts: why not the one in the first place, and why not the
/// one in the second.
// IMPLEMENTS: REQ-BOOT-005
pub fn start(
    words: &mut impl Words,
    first: Result<Found, Refusal>,
    second: Result<Found, Refusal>,
) -> Result<u32, [Refusal; 2]> {
    let version = |place: Result<Found, Refusal>| place.ok().map(|found| found.version);
    let decided = update::start(words.kept(), words.said(), version(first), version(second));
    words.tell(decided.kept.trial);
    words.keep(decided.kept);
    let started = match decided.slot {
        Some(Slot::First) => first.ok(),
        Some(Slot::Second) => second.ok(),
        None => None,
    };
    // A system that is whole and does not start is too old.
    let why = |place: Result<Found, Refusal>| place.err().unwrap_or(Refusal::Old);
    match started {
        Some(found) => Ok(found.start),
        None => Err([why(first), why(second)]),
    }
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
        let list = list(7, &[kernel, task]).unwrap();
        let mut signature = [0; 2348];
        SIGNER.sign(3, &[9; 32], &list, &mut signature);
        (list, signature)
    }

    /// The system of [`signed`], as `check` finds it.
    const FOUND: Found = Found {
        version: 7,
        start: 0x4000,
    };

    // TESTS: REQ-BOOT-001
    // TESTS: REQ-BOOT-002
    #[test]
    fn a_signed_system_is_started_at_its_first_image() {
        let flash = flash();
        let (list, signature) = signed(&flash);
        let checked = check(&SIGNER.key(), &list, &signature, image(&flash));
        assert_eq!(checked, Ok(FOUND));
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
        assert_eq!(check(&key, &list, &signature, image(&changed)), Ok(FOUND));
    }

    // TESTS: REQ-BOOT-001
    #[test]
    fn a_list_that_is_changed_after_it_was_signed_is_refused() {
        let flash = flash();
        let (list, signature) = signed(&flash);
        let key = SIGNER.key();
        // The number of images, the version, where an image starts, its
        // length, its hash, and what follows the last entry.
        for place in [0, 4, 8, 12, 16, 47, 48, 88, LIST - 1] {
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
        let none = list(1, &[]).unwrap();
        let checked = check(&key, &none, &sign(&none), image(&flash));
        assert_eq!(checked, Err(Refusal::List));
        // More images than a list has room for.
        let mut many = list(1, &[entry(0x4000, &flash[0x4000..0x4100])]).unwrap();
        many[0] = IMAGES as u8 + 1;
        let checked = check(&key, &many, &sign(&many), image(&flash));
        assert_eq!(checked, Err(Refusal::List));
        many[..4].copy_from_slice(&u32::MAX.to_le_bytes());
        let checked = check(&key, &many, &sign(&many), image(&flash));
        assert_eq!(checked, Err(Refusal::List));
        // An image where the board has no flash.
        let outside = list(1, &[entry(0xFFFF, &flash[..2])]).unwrap();
        let checked = check(&key, &outside, &sign(&outside), image(&flash));
        assert_eq!(checked, Err(Refusal::List));
    }

    // TESTS: REQ-BOOT-002
    #[test]
    fn a_list_has_room_for_sixteen_images_and_no_more() {
        let flash = flash();
        let entries: Vec<_> = (0..17).map(|i| entry(0x100 * i, &flash[..8])).collect();
        assert_eq!(list(1, &entries), None);
        let full = list(0x0403_0201, &entries[..16]).unwrap();
        assert_eq!(full[..8], [16, 0, 0, 0, 1, 2, 3, 4]);
        assert_eq!(full[LIST - ENTRY..], entries[15]);
        let key = SIGNER.key();
        let flash: Vec<u8> = flash[..8].iter().copied().cycle().take(0x2000).collect();
        // Every image is the same eight bytes, and the first is at zero.
        let checked = check(&key, &full, &sign(&full), image(&flash));
        let found = Found {
            version: 0x0403_0201,
            start: 0,
        };
        assert_eq!(checked, Ok(found));
    }

    /// The words of a device, and whether the power fails before the
    /// first stage replaces what it keeps.
    #[derive(Default)]
    struct Device {
        kept: (u32, u32),
        said: (u32, u32),
        told: u32,
        fails: bool,
    }

    impl Words for Device {
        fn kept(&mut self) -> Kept {
            let (least, trial) = self.kept;
            Kept { least, trial }
        }

        fn said(&self) -> Said {
            let (wanted, good) = self.said;
            Said { wanted, good }
        }

        fn tell(&mut self, trial: u32) {
            self.said = (0, 0);
            self.told = trial;
        }

        fn keep(&mut self, kept: Kept) {
            if !self.fails {
                self.kept = (kept.least, kept.trial);
            }
        }
    }

    /// A system of version `version` whose kernel is at `start`.
    fn system(version: u32, start: u32) -> Result<Found, Refusal> {
        Ok(Found { version, start })
    }

    // TESTS: REQ-BOOT-005
    #[test]
    fn an_update_is_tried_called_good_and_settled_on() {
        let (old, new) = (system(1, 0x4000), system(2, 0x8000));
        let mut device = Device::default();
        // A new device with one system.
        assert_eq!(start(&mut device, old, Err(Refusal::Signature)), Ok(0x4000));
        assert_eq!((device.kept, device.told), ((1, 0), 0));
        // The system has received a newer one and wants it tried.
        device.said = (2, 0);
        assert_eq!(start(&mut device, old, new), Ok(0x8000));
        assert_eq!((device.kept, device.said, device.told), ((1, 2), (0, 0), 2));
        // The new system says that it runs well.
        device.said = (0, 2);
        assert_eq!(start(&mut device, old, new), Ok(0x8000));
        assert_eq!((device.kept, device.said, device.told), ((2, 0), (0, 0), 0));
        // From now on the old system does not start, even alone.
        assert_eq!(
            start(&mut device, old, Err(Refusal::Image)),
            Err([Refusal::Old, Refusal::Image])
        );
        assert_eq!(device.kept, (2, 0));
    }

    // TESTS: REQ-BOOT-005
    #[test]
    fn an_update_that_is_not_called_good_is_left_for_the_system_before() {
        let (old, new) = (system(1, 0x4000), system(2, 0x8000));
        let mut device = Device {
            kept: (1, 0),
            said: (2, 0),
            ..Device::default()
        };
        assert_eq!(start(&mut device, old, new), Ok(0x8000));
        // The new system says nothing, and the device starts again.
        assert_eq!(start(&mut device, old, new), Ok(0x4000));
        assert_eq!((device.kept, device.told), ((1, 0), 0));
        // And again, as long as nothing is asked for.
        assert_eq!(start(&mut device, old, new), Ok(0x4000));
    }

    // TESTS: REQ-BOOT-005
    #[test]
    fn what_the_system_left_is_taken_back_before_anything_is_kept() {
        let (old, new) = (system(1, 0x4000), system(2, 0x8000));
        // The old system asks for a trial and calls the new one good in
        // the same breath, and the power fails before the first stage has
        // written that a trial has begun.
        let mut device = Device {
            kept: (1, 0),
            said: (2, 2),
            fails: true,
            ..Device::default()
        };
        assert_eq!(start(&mut device, old, new), Ok(0x8000));
        assert_eq!((device.kept, device.said), ((1, 0), (0, 0)));
        // At the next start nothing is on trial and nothing is called
        // good: the new system has not been settled on without a trial.
        device.fails = false;
        assert_eq!(start(&mut device, old, new), Ok(0x4000));
        assert_eq!(device.kept, (1, 0));
        // The same with a trial that began: it needs a word that is left
        // after it began.
        device.said = (2, 2);
        assert_eq!(start(&mut device, old, new), Ok(0x8000));
        assert_eq!((device.kept, device.said), ((1, 2), (0, 0)));
        assert_eq!(start(&mut device, old, new), Ok(0x4000));
    }

    // TESTS: REQ-BOOT-005
    #[test]
    fn when_no_system_starts_each_place_has_its_reason() {
        let mut device = Device {
            kept: (5, 0),
            ..Device::default()
        };
        let refused = start(&mut device, system(4, 0x4000), system(3, 0x8000));
        assert_eq!(refused, Err([Refusal::Old, Refusal::Old]));
        let refused = start(&mut device, Err(Refusal::Image), Err(Refusal::Signature));
        assert_eq!(refused, Err([Refusal::Image, Refusal::Signature]));
        assert_eq!(device.kept, (5, 0));
        // One that may start starts, whatever the other is.
        let started = start(&mut device, Err(Refusal::List), system(5, 0x8000));
        assert_eq!(started, Ok(0x8000));
    }
}
