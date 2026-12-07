//! The interrupt lines of devices, on the nested vectored interrupt
//! controller (NVIC).
//!
//! Every line enters the kernel through the same handler, at the priority
//! of every other exception, so the kernel still never nests. The kernel
//! holds a line back by disabling it and lets it through by enabling it.
//!
//! Which bit of which register belongs to a line is worked out by pure
//! functions that are model-checked; the code that touches the registers
//! only reads and writes what they compute.

/// The number of interrupt lines that the vector table has an entry for,
/// and so the number that can be let through: what the boards at hand
/// need. A Cortex-M33 can have up to 480, a Cortex-M4 up to 240.
pub const LINES: u32 = 96;

/// The number of the exception of line 0.
const FIRST: u32 = 16;

/// The exception that is active, in the interrupt control and state
/// register.
const ACTIVE: u32 = 0x1FF;

/// The interrupt line whose exception is active according to the interrupt
/// control and state register, if it is one of a device.
// IMPLEMENTS: REQ-IRQ-004
pub fn active_line(icsr: u32) -> Option<u32> {
    (icsr & ACTIVE)
        .checked_sub(FIRST)
        .filter(|line| *line < LINES)
}

/// Where `line` is in the registers that have a bit for each line: the
/// number of the register, and the bit. `None` if there is no such line.
// IMPLEMENTS: REQ-IRQ-004
pub fn bit_of(line: u32) -> Option<(usize, u32)> {
    (line < LINES).then_some(((line / 32) as usize, 1 << (line % 32)))
}

#[cfg(target_arch = "arm")]
mod registers;
#[cfg(target_arch = "arm")]
pub use registers::Nvic;

#[cfg(test)]
mod tests {
    use super::*;

    // TESTS: REQ-IRQ-004
    #[test]
    fn the_active_line_is_the_exception_number_less_sixteen() {
        assert_eq!(active_line(16), Some(0));
        assert_eq!(active_line(17), Some(1));
        assert_eq!(active_line(16 + 95), Some(95));
        // The other fields of the register do not matter.
        assert_eq!(active_line(0xFFFF_FE00 | 49), Some(33));
    }

    // TESTS: REQ-IRQ-004
    #[test]
    fn an_exception_that_is_no_interrupt_line_has_none() {
        // Thread mode, the system call, the timer.
        for exception in [0, 11, 15] {
            assert_eq!(active_line(exception), None);
        }
        // A line that the vector table has no entry for.
        assert_eq!(active_line(16 + 96), None);
        assert_eq!(active_line(0x1FF), None);
    }

    // TESTS: REQ-IRQ-004
    #[test]
    fn a_line_has_one_bit_in_one_register() {
        assert_eq!(bit_of(0), Some((0, 1)));
        assert_eq!(bit_of(1), Some((0, 2)));
        assert_eq!(bit_of(31), Some((0, 1 << 31)));
        assert_eq!(bit_of(32), Some((1, 1)));
        assert_eq!(bit_of(33), Some((1, 2)));
        assert_eq!(bit_of(95), Some((2, 1 << 31)));
        assert_eq!(bit_of(96), None);
        assert_eq!(bit_of(u32::MAX), None);
    }
}

/// Model-checked proofs (run with `cargo kani`).
#[cfg(kani)]
mod proofs {
    use super::*;

    // MODEL-CHECKS: REQ-IRQ-004
    #[kani::proof]
    fn lines_have_bits_of_their_own_in_registers_that_exist() {
        let (line, other): (u32, u32) = (kani::any(), kani::any());
        match bit_of(line) {
            Some((register, bit)) => {
                assert!(line < LINES);
                // The vector table has an entry for the line, the register
                // is one of those for the lines, and the bit is one bit.
                assert!(register < (LINES / 32) as usize);
                assert!(bit.is_power_of_two());
                if other != line {
                    assert!(bit_of(other) != Some((register, bit)));
                }
            }
            None => assert!(line >= LINES),
        }
    }

    // MODEL-CHECKS: REQ-IRQ-004
    #[kani::proof]
    fn the_active_line_is_one_that_has_a_bit() {
        let icsr: u32 = kani::any();
        match active_line(icsr) {
            Some(line) => {
                assert!(bit_of(line).is_some());
                assert!(icsr & ACTIVE == line + FIRST);
            }
            None => assert!(icsr & ACTIVE < FIRST || icsr & ACTIVE >= FIRST + LINES),
        }
    }
}
