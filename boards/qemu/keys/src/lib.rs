//! The key of a device, kept by one task (ADR 0047).
//!
//! A device keeps a secret key of 32 bytes in a page of its flash, which
//! a system gives one task as the device `key`. No other task can read it:
//! the memory protection stops it, as it stops a task that reads another's
//! memory. The task that has the key answers whoever its system lets send
//! to it with a tag: HMAC-SHA-256 with the key (ADR 0046) of the number of
//! the asking task and the four words it sent, cut to 128 bits as RFC 4868
//! does. A task can have a tag for what it says itself, and none for what
//! another says.
//!
//! A task contains no unsafe code (ADR 0014), and the page is not read
//! without. So this library reads it for the task that keeps the key, in
//! `key` (built for the boards only), which is safe to call: the kernel
//! stops a task that calls it without having been given the device.

#![no_std]
#![cfg_attr(
    target_os = "none",
    allow(unsafe_code, reason = "The page of the key is read through a pointer")
)]

use dertos_core::hmac::{Keyed, mac};

include!(concat!(env!("OUT_DIR"), "/keys.rs"));

/// What a task sends, and what it gets back: four words.
pub type Message = [u32; 4];

/// The tag of `message` from task `from`, with the key that `key` was made
/// ready from: the first 16 bytes of HMAC-SHA-256 of the number of the
/// task, in four bytes, followed by the four words, each with its least
/// significant byte first, and as four words, read the same way.
// IMPLEMENTS: REQ-KEY-001
pub fn tag(key: &Keyed, from: usize, message: Message) -> Message {
    let mut said = [0; 20];
    let number = u32::try_from(from).unwrap_or(u32::MAX);
    let words = [number].into_iter().chain(message);
    for (bytes, word) in said.as_chunks_mut::<4>().0.iter_mut().zip(words) {
        *bytes = word.to_le_bytes();
    }
    let tag = mac(key, &said);
    let mut words = [0; 4];
    for (word, bytes) in words.iter_mut().zip(tag.as_chunks::<4>().0) {
        *word = u32::from_le_bytes(*bytes);
    }
    words
}

/// The key of the device, read from its page. Only the task that its
/// system gives the device `key` may call it; any other is stopped.
#[cfg(target_os = "none")]
pub fn key() -> [u8; 32] {
    let mut key = [0; 32];
    for (at, byte) in key.iter_mut().enumerate() {
        // SAFETY: the 32 bytes from `BASE` are in the page of the key,
        // which is flash: reading them changes nothing. A task that does
        // not have the page is stopped by the processor.
        *byte = unsafe { core::ptr::read_volatile((BASE as *const u8).wrapping_add(at)) };
    }
    key
}

#[cfg(test)]
mod tests {
    use super::*;
    use dertos_core::hmac::{hmac, keyed};

    // TESTS: REQ-KEY-001
    #[test]
    fn a_tag_is_the_start_of_the_hmac_of_the_task_and_the_message() {
        let message = [1, 0x0203_0405, 0, u32::MAX];
        let said = [
            [7, 0, 0, 0],
            [1, 0, 0, 0],
            [5, 4, 3, 2],
            [0, 0, 0, 0],
            [0xFF; 4],
        ]
        .concat();
        let whole = hmac(&TEST, &said);
        let tag = tag(&keyed(&TEST), 7, message);
        let bytes: [[u8; 4]; 4] = tag.map(u32::to_le_bytes);
        assert_eq!(bytes.as_flattened(), &whole[..16]);
    }

    // TESTS: REQ-KEY-001
    #[test]
    fn the_same_message_from_another_task_or_with_another_key_has_another_tag() {
        let message = [1, 2, 3, 4];
        let (test, other) = (keyed(&TEST), keyed(&[0; 32]));
        assert_ne!(tag(&test, 1, message), tag(&test, 2, message));
        assert_ne!(tag(&test, 1, message), tag(&other, 1, message));
        assert_eq!(tag(&test, 1, message), tag(&test, 1, message));
    }

    // TESTS: REQ-KEY-001
    #[test]
    fn a_number_too_large_for_a_word_is_said_as_the_largest() {
        let message = [0; 4];
        let largest = usize::try_from(u32::MAX).unwrap_or(usize::MAX);
        let test = keyed(&TEST);
        assert_eq!(
            tag(&test, usize::MAX, message),
            tag(&test, largest, message)
        );
    }
}
