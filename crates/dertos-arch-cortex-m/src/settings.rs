//! What is set once and never changes while a system runs, in one number
//! that shows a change of any bit of it (ADR 0044).
//!
//! The shell relies on such settings: traps do not nest because all
//! exceptions and interrupt lines have the same priority, and the faults of
//! a task come to the kernel because no other handler is enabled for them.

/// One number for the words `held`. Two lists that differ in one bit of
/// one word have different numbers.
pub fn sum(held: impl Iterator<Item = u32>) -> u32 {
    held.fold(0, |sum, word| sum.rotate_left(1) ^ word)
}

#[cfg(target_arch = "arm")]
mod registers {
    use super::sum;

    /// Settings of the processor, each with the bits that do not change.
    const PROCESSOR: [(usize, u32); 6] = [
        // AIRCR: the grouping of priorities, and what the security states
        // share. The rest is a key and requests.
        (0xE000_ED0C, 0xE700),
        // CCR: what counts as a fault.
        (0xE000_ED14, u32::MAX),
        // SHPR1 to SHPR3: the priorities of the exceptions.
        (0xE000_ED18, u32::MAX),
        (0xE000_ED1C, u32::MAX),
        (0xE000_ED20, u32::MAX),
        // SHCSR: which faults have a handler of their own. The rest is what
        // is pending or runs.
        (0xE000_ED24, 0x000F_0000),
    ];

    /// How many times 32 interrupt lines there are, less one (`ICTR`).
    const LINES: usize = 0xE000_E004;
    /// The priorities of the lines, four in a word.
    const PRIORITIES: usize = 0xE000_E400;

    /// One number for the settings of the processor, the priorities of all
    /// interrupt lines, and the registers `others`, each with the bits of
    /// it that count.
    ///
    /// # Safety
    ///
    /// Must be called in privileged mode, by the kernel. Each of `others`
    /// must be a register that reading does not change, and no memory.
    // IMPLEMENTS: REQ-SET-001
    pub unsafe fn settings(others: &[(usize, u32)]) -> u32 {
        // SAFETY: every Cortex-M processor has the registers named here,
        // and reading them changes nothing; the caller answers for others.
        let read = |address: usize| unsafe { core::ptr::read_volatile(address as *const u32) };
        let registers = PROCESSOR.iter().chain(others);
        let registers = registers.map(|(address, counts)| read(*address) & counts);
        let words = (read(LINES) as usize & 0xF).wrapping_add(1).wrapping_mul(8);
        let priorities = (0..words).map(|word| read(PRIORITIES.wrapping_add(word.wrapping_mul(4))));
        sum(registers.chain(priorities))
    }
}

#[cfg(target_arch = "arm")]
pub use registers::settings;

#[cfg(test)]
mod tests {
    use super::sum;

    // TESTS: REQ-SET-001
    #[test]
    fn a_change_of_any_bit_changes_the_number() {
        let held = [0x0000_0200, 0, u32::MAX, 0x1234_5678, 7];
        let before = sum(held.into_iter());
        for word in 0..held.len() {
            for bit in 0..32 {
                let mut changed = held;
                changed[word] ^= 1 << bit;
                assert_ne!(sum(changed.into_iter()), before, "word {word}, bit {bit}");
            }
        }
    }

    // TESTS: REQ-SET-001
    #[test]
    fn each_word_is_turned_by_its_place() {
        assert_eq!(sum([1, 0, 3].into_iter()), 0b111);
        // What that costs: two changes at once can cancel each other out.
        assert_eq!(sum([1, 2, 3].into_iter()), sum([0, 0, 3].into_iter()));
    }
}
