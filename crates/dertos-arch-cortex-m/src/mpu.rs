//! Memory protection: the regions that a task may use, as the registers of
//! the protection unit hold them.
//!
//! While a task runs, the unit holds the regions of that task and nothing
//! else, so unprivileged code can reach no other memory. The kernel runs
//! privileged and keeps its access to everything outside those regions.
//!
//! The two generations of the unit differ in how a region is encoded
//! ([`v7`], [`v8`]) and agree in where the registers are.

pub mod v7;
pub mod v8;

#[cfg(target_arch = "arm")]
mod registers;

use dertos_kernel::config::Region;
use dertos_kernel::{Mirror, regions_of};

#[cfg(not(armv8m))]
pub use v7::protect;
#[cfg(armv8m)]
pub use v8::protect;

/// The number of regions a task can have.
pub const SLOTS: usize = 4;

/// The regions of one task as register values: for each, `MPU_RBAR` and the
/// register after it (`MPU_RASR` on ARMv7-M, `MPU_RLAR` on ARMv8-M). A slot
/// that is not used holds zeros, which leave its region disabled.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Protection([[u32; 2]; SLOTS]);

impl Mirror for Protection {
    type Image = Self;

    fn mirror(self) -> Self {
        Self(self.0.map(|slot| slot.map(|register| !register)))
    }
}

impl Protection {
    /// No access to anything.
    pub const NONE: Self = Self([[0; 2]; SLOTS]);

    /// The regions of task `tid`, each as `encode` gives it. `None` if a
    /// region cannot be encoded, or if the task has more than [`SLOTS`].
    // IMPLEMENTS: REQ-MPU-005
    fn new(
        regions: &[Region],
        tid: usize,
        encode: impl Fn(&Region) -> Option<[u32; 2]>,
    ) -> Option<Self> {
        let mut slots = [[0; 2]; SLOTS];
        let mut free = slots.iter_mut();
        for region in regions_of(regions, tid) {
            *free.next()? = encode(region)?;
        }
        Some(Self(slots))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dertos_kernel::config::{Access, Owner};

    // TESTS: REQ-KRN-004
    #[test]
    fn the_mirror_of_what_the_unit_holds_has_every_bit_inverted() {
        let ones = Protection([[u32::MAX; 2]; SLOTS]);
        assert_eq!(Protection::NONE.mirror(), ones);
        assert_eq!(ones.mirror(), Protection::NONE);
    }

    fn region(tid: usize, base: u32) -> Region {
        Region {
            owner: Owner::Task(tid),
            base,
            size: 0x100,
            access: Access::ReadWrite,
            shared: false,
        }
    }

    /// Stands in for an encoder: refuses a region at address zero.
    fn encode(region: &Region) -> Option<[u32; 2]> {
        (region.base != 0).then_some([region.base, 1])
    }

    // TESTS: REQ-MPU-005
    #[test]
    fn a_task_gets_its_own_regions_and_no_others() {
        let regions = [region(1, 0x100), region(0, 0x200), region(1, 0x300)];
        let of_1 = Protection::new(&regions, 1, encode).unwrap();
        assert_eq!(of_1.0, [[0x100, 1], [0x300, 1], [0, 0], [0, 0]]);
        let of_0 = Protection::new(&regions, 0, encode).unwrap();
        assert_eq!(of_0.0, [[0x200, 1], [0, 0], [0, 0], [0, 0]]);
        // A task without regions can reach nothing.
        assert_eq!(Protection::new(&regions, 2, encode), Some(Protection::NONE));
    }

    // TESTS: REQ-MPU-005
    #[test]
    fn regions_that_the_unit_cannot_hold_are_refused() {
        let four = [0x100, 0x200, 0x300, 0x400].map(|base| region(0, base));
        assert!(Protection::new(&four, 0, encode).is_some());
        let five = [0x100, 0x200, 0x300, 0x400, 0x500].map(|base| region(0, base));
        assert_eq!(Protection::new(&five, 0, encode), None);
        // One that cannot be encoded is not left out.
        let unencodable = [region(0, 0x100), region(0, 0)];
        assert_eq!(Protection::new(&unencodable, 0, encode), None);
    }
}
