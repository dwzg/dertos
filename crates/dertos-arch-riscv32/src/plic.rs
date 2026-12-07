//! The interrupt lines of devices, on the platform-level interrupt
//! controller (PLIC).
//!
//! The controller hands an interrupt to the kernel when the kernel claims
//! it, and holds that line back from then on until the kernel tells it
//! that the interrupt has been dealt with. That is how the kernel holds a
//! line back and lets it through again.

/// The number of interrupt sources that a controller can have. Source 0
/// stands for "no interrupt".
pub const SOURCES: u32 = 1024;

/// Where `line` is in the registers that have a bit for each source: the
/// number of the register, and the bit. `None` if no source has that
/// number.
// IMPLEMENTS: REQ-IRQ-004
pub fn bit_of(line: u32) -> Option<(usize, u32)> {
    (0 < line && line < SOURCES).then_some(((line / 32) as usize, 1 << (line % 32)))
}

#[cfg(target_arch = "riscv32")]
mod registers;
#[cfg(target_arch = "riscv32")]
pub use registers::Plic;

#[cfg(test)]
mod tests {
    use super::*;

    // TESTS: REQ-IRQ-004
    #[test]
    fn a_source_has_one_bit_in_one_register() {
        assert_eq!(bit_of(1), Some((0, 2)));
        assert_eq!(bit_of(10), Some((0, 1 << 10)));
        assert_eq!(bit_of(31), Some((0, 1 << 31)));
        assert_eq!(bit_of(32), Some((1, 1)));
        assert_eq!(bit_of(1023), Some((31, 1 << 31)));
    }

    // TESTS: REQ-IRQ-004
    #[test]
    fn what_is_no_source_has_none() {
        assert_eq!(bit_of(0), None);
        assert_eq!(bit_of(1024), None);
        assert_eq!(bit_of(u32::MAX), None);
    }
}

/// Model-checked proofs (run with `cargo kani`).
#[cfg(kani)]
mod proofs {
    use super::*;

    // MODEL-CHECKS: REQ-IRQ-004
    #[kani::proof]
    fn sources_have_bits_of_their_own_in_registers_that_exist() {
        let (line, other): (u32, u32) = (kani::any(), kani::any());
        match bit_of(line) {
            Some((register, bit)) => {
                assert!(0 < line && line < SOURCES);
                assert!(register < (SOURCES / 32) as usize);
                assert!(bit.is_power_of_two());
                if other != line {
                    assert!(bit_of(other) != Some((register, bit)));
                }
            }
            None => assert!(line == 0 || line >= SOURCES),
        }
    }
}
