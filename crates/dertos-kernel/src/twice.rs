//! Values that are kept twice (ADR 0024).
//!
//! Memory can change under a hardware fault. What the kernel and a board
//! keep between two entries is therefore kept twice, the second time with
//! every bit inverted, and is used only if the two copies still fit each
//! other. A change to one of the copies shows, whatever it is; so does
//! memory that has become all zeros or all ones.

/// A value of which a second form can be kept: its bits, each inverted.
pub trait Mirror: Copy {
    /// What holds the inverted bits. A number is its own image; a
    /// reference has none in safe code, so its image is its address as a
    /// number.
    type Image: Copy + PartialEq;

    /// The bits of the value, each inverted.
    #[must_use]
    fn mirror(self) -> Self::Image;
}

impl Mirror for u32 {
    type Image = Self;

    fn mirror(self) -> Self {
        !self
    }
}

impl Mirror for u64 {
    type Image = Self;

    fn mirror(self) -> Self {
        !self
    }
}

impl Mirror for usize {
    type Image = Self;

    fn mirror(self) -> Self {
        !self
    }
}

/// A value and its mirror. There is no way to write the one without the
/// other, and none to read the value without the comparison.
#[derive(Clone, Copy)]
pub struct Twice<T: Mirror> {
    is: T,
    not: T::Image,
}

impl<T: Mirror> Twice<T> {
    /// Keeps `value` twice.
    pub fn new(value: T) -> Self {
        Self {
            is: value,
            not: value.mirror(),
        }
    }

    /// Keeps `value` instead, twice.
    pub fn set(&mut self, value: T) {
        self.is = value;
        self.not = value.mirror();
    }

    /// The value, or `None` if the two copies do not fit each other any
    /// more: then the memory has changed since the value was written.
    // IMPLEMENTS: REQ-KRN-004
    pub fn get(&self) -> Option<T> {
        (self.not == self.is.mirror()).then_some(self.is)
    }

    /// Changes one of the copies only, as a fault of the memory does.
    #[cfg(test)]
    pub(crate) fn damage(&mut self, change: impl FnOnce(&mut T)) {
        change(&mut self.is);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const VALUES: [u64; 5] = [0, 1, 77, 0x8000_0000_0000_0000, u64::MAX];

    // TESTS: REQ-KRN-004
    #[test]
    fn a_value_is_read_as_it_was_written() {
        for value in VALUES {
            assert_eq!(Twice::new(value).get(), Some(value));
        }
    }

    // TESTS: REQ-KRN-004
    #[test]
    fn a_changed_bit_in_either_copy_is_noticed() {
        for value in VALUES {
            for bit in 0..u64::BITS {
                let mut kept = Twice::new(value);
                kept.is ^= 1 << bit;
                assert_eq!(kept.get(), None);
                let mut kept = Twice::new(value);
                kept.not ^= 1 << bit;
                assert_eq!(kept.get(), None);
            }
        }
    }

    // TESTS: REQ-KRN-004
    #[test]
    fn the_mirror_of_a_number_has_every_bit_inverted() {
        assert_eq!((0_u32.mirror(), u32::MAX.mirror()), (u32::MAX, 0));
        assert_eq!((0_u64.mirror(), u64::MAX.mirror()), (u64::MAX, 0));
        assert_eq!((0_usize.mirror(), usize::MAX.mirror()), (usize::MAX, 0));
    }

    // TESTS: REQ-KRN-004
    #[test]
    fn copies_that_have_become_the_same_are_noticed() {
        for same in [0, u64::MAX] {
            let kept = Twice {
                is: same,
                not: same,
            };
            assert_eq!(kept.get(), None);
        }
    }
}
