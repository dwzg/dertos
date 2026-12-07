//! Physical memory protection (PMP): the regions that a task may use, as
//! the processor's registers hold them.
//!
//! While a task runs, the PMP entries are the regions of that task and
//! nothing else, so user mode can reach no other memory. The kernel runs in
//! machine mode, which the entries do not restrict.
//!
//! An entry is a configuration byte and an address register:
//!
//! - configuration: read in bit 0, write in bit 1, execute in bit 2, the
//!   kind of address matching in bits 4:3, lock in bit 7;
//! - address, with the matching kind NAPOT: the base address shifted right
//!   by two, with its low bits replaced by a zero followed by ones. As many
//!   ones as there are give the size: none for 8 bytes, one for 16, and so
//!   on.
//!
//! So a region is a power of two in size, at least 8 bytes, and its base a
//! multiple of its size.

#[cfg(target_arch = "riscv32")]
mod csr;

use dertos_kernel::config::{Access, Region};
use dertos_kernel::{Mirror, regions_of};

/// Smallest region size in bytes.
pub const MIN_SIZE: u32 = 8;

/// The number of regions a task can have: the entries of `pmpcfg0`.
pub const SLOTS: usize = 4;

const READ: u8 = 1;
const WRITE: u8 = 1 << 1;
const EXECUTE: u8 = 1 << 2;
const NAPOT: u8 = 0b11 << 3;

/// What programs one PMP entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Entry {
    /// The entry's byte of a `pmpcfg` register.
    pub config: u8,
    /// Value for the entry's `pmpaddr` register.
    pub address: u32,
}

/// Computes the entry that grants user mode `access` to the `size` bytes
/// starting at `base`.
///
/// Returns `None` if the request cannot be represented exactly: `size` is
/// not a power of two, is below [`MIN_SIZE`], or `base` is not a multiple of
/// `size`. The function never rounds a region, because rounding would grant
/// access to memory that was not requested.
// IMPLEMENTS: REQ-MPU-004
// IMPLEMENTS: REQ-MPU-002
pub fn encode_region(base: u32, size: u32, access: Access) -> Option<Entry> {
    if !size.is_power_of_two() || size < MIN_SIZE || !base.is_multiple_of(size) {
        return None;
    }
    let permissions = match access {
        Access::ReadOnly => READ,
        Access::ReadWrite => READ | WRITE,
        Access::ReadExecute => READ | EXECUTE,
    };
    Some(Entry {
        config: NAPOT | permissions,
        // In units of four bytes: the base, then a zero and the ones.
        address: base >> 2 | size.checked_sub(1)? >> 3,
    })
}

/// The regions of one task as register values: `pmpcfg0` and the four
/// address registers it configures. An entry that is not used is zero,
/// which leaves it off.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Protection {
    config: u32,
    addresses: [u32; SLOTS],
}

impl Protection {
    /// No access to anything.
    pub const NONE: Self = Self {
        config: 0,
        addresses: [0; SLOTS],
    };
}

impl Mirror for Protection {
    type Image = Self;

    fn mirror(self) -> Self {
        Self {
            config: !self.config,
            addresses: self.addresses.map(|address| !address),
        }
    }
}

/// The regions of task `tid` as the registers hold them. `None` if one
/// cannot be represented exactly, or if the task has more than [`SLOTS`].
// IMPLEMENTS: REQ-MPU-005
pub fn protect(regions: &[Region], tid: usize) -> Option<Protection> {
    let mut protection = Protection::NONE;
    let mut free = (0..).step_by(8).zip(&mut protection.addresses);
    for region in regions_of(regions, tid) {
        let entry = encode_region(region.base, region.size, region.access)?;
        let (shift, address) = free.next()?;
        *address = entry.address;
        protection.config |= u32::from(entry.config) << shift;
    }
    Some(protection)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dertos_kernel::config::Owner;

    // TESTS: REQ-KRN-004
    #[test]
    fn the_mirror_of_what_the_unit_holds_has_every_bit_inverted() {
        let ones = Protection {
            config: u32::MAX,
            addresses: [u32::MAX; SLOTS],
        };
        assert_eq!(Protection::NONE.mirror(), ones);
        assert_eq!(ones.mirror(), Protection::NONE);
    }

    // TESTS: REQ-MPU-004
    #[test]
    fn encodes_read_write_data_region() {
        let entry = encode_region(0x8010_0000, 0x400, Access::ReadWrite).unwrap();
        assert_eq!(entry.config, 0b11 << 3 | 0b011);
        // 0x400 bytes are 0x100 words: a zero and seven ones.
        assert_eq!(entry.address, 0x8010_0000 >> 2 | 0x7F);
    }

    // TESTS: REQ-MPU-004
    #[test]
    fn encodes_read_execute_code_region() {
        let entry = encode_region(0x8000_0000, 0x10_0000, Access::ReadExecute).unwrap();
        assert_eq!(entry.config, 0b11 << 3 | 0b101);
        assert_eq!(entry.address, 0x2000_0000 | 0x1_FFFF);
    }

    // TESTS: REQ-MPU-004
    #[test]
    fn encodes_the_smallest_read_only_region() {
        let entry = encode_region(0x8000_0008, 8, Access::ReadOnly).unwrap();
        assert_eq!(entry.config, 0b11 << 3 | 0b001);
        assert_eq!(entry.address, 0x2000_0002);
    }

    // TESTS: REQ-MPU-004
    #[test]
    fn the_largest_region_is_half_the_address_space() {
        let entry = encode_region(0x8000_0000, 0x8000_0000, Access::ReadOnly).unwrap();
        assert_eq!(entry.address, 0x2000_0000 | 0x0FFF_FFFF);
    }

    // TESTS: REQ-MPU-002
    #[test]
    fn no_kind_of_access_is_writable_and_executable() {
        for access in [Access::ReadOnly, Access::ReadWrite, Access::ReadExecute] {
            let entry = encode_region(0x8000_0000, 0x400, access).unwrap();
            assert_ne!(entry.config & (WRITE | EXECUTE), WRITE | EXECUTE);
        }
    }

    // TESTS: REQ-MPU-004
    #[test]
    fn rejects_requests_that_cannot_be_exact() {
        let rw = Access::ReadWrite;
        assert_eq!(encode_region(0x8000_0000, 0, rw), None);
        assert_eq!(encode_region(0x8000_0000, 4, rw), None);
        assert_eq!(encode_region(0x8000_0000, 24, rw), None);
        assert_eq!(encode_region(0x8000_0010, 32, rw), None);
        assert!(encode_region(0x8000_0020, 32, rw).is_some());
    }

    fn region(tid: usize, base: u32, access: Access) -> Region {
        Region {
            owner: Owner::Task(tid),
            base,
            size: 0x400,
            access,
            shared: false,
        }
    }

    // TESTS: REQ-MPU-005
    #[test]
    fn a_task_gets_its_own_regions_and_no_others() {
        let regions = [
            region(0, 0x8010_0000, Access::ReadWrite),
            region(1, 0x8010_0400, Access::ReadWrite),
            region(0, 0x8000_0000, Access::ReadExecute),
        ];
        let stack = encode_region(0x8010_0000, 0x400, Access::ReadWrite).unwrap();
        let code = encode_region(0x8000_0000, 0x400, Access::ReadExecute).unwrap();
        let expected = Protection {
            config: u32::from(code.config) << 8 | u32::from(stack.config),
            addresses: [stack.address, code.address, 0, 0],
        };
        assert_eq!(protect(&regions, 0), Some(expected));
        // A task without regions can reach nothing.
        assert_eq!(protect(&regions, 2), Some(Protection::NONE));
    }

    // TESTS: REQ-MPU-005
    #[test]
    fn regions_that_the_entries_cannot_hold_are_refused() {
        let at = |base| region(0, base, Access::ReadOnly);
        let four = [0x400, 0x800, 0xC00, 0x1000].map(at);
        let config = protect(&four, 0).map(|protection| protection.config);
        assert_eq!(config, Some(0x1919_1919));
        let five = [0x400, 0x800, 0xC00, 0x1000, 0x1400].map(at);
        assert_eq!(protect(&five, 0), None);
        // One that cannot be represented is refused, not rounded or left out.
        let odd = [at(0x400), at(0x500)];
        assert_eq!(protect(&odd, 0), None);
    }
}

/// Model-checked proof (run with `cargo kani`).
///
/// The harness decodes the entry the way the hardware does and checks the
/// result against the request, for every possible input.
#[cfg(kani)]
mod proofs {
    use super::*;

    fn any_access() -> Access {
        match kani::any::<u8>() % 3 {
            0 => Access::ReadOnly,
            1 => Access::ReadWrite,
            _ => Access::ReadExecute,
        }
    }

    // MODEL-CHECKS: REQ-MPU-004
    #[kani::proof]
    fn encode_region_is_exact() {
        let (base, size): (u32, u32) = kani::any();
        let access = any_access();

        let representable = size.count_ones() == 1 && size >= 8 && base % size == 0;
        let Some(entry) = encode_region(base, size, access) else {
            assert!(!representable);
            return;
        };
        assert!(representable);

        // The address range, decoded as the hardware decodes it: the ones
        // at the low end give the size, and the bits above the zero that
        // follows them the base.
        let ones = entry.address.trailing_ones();
        assert!(1u64 << (ones + 3) == size as u64);
        let above = entry.address as u64 & !((1u64 << (ones + 1)) - 1);
        assert!(above << 2 == base as u64);

        // Matched as a power-of-two range, not locked, reserved bits clear.
        assert!((entry.config >> 3) & 0b11 == 0b11);
        assert!(entry.config & 0b1110_0000 == 0);

        // Permissions: readable, and exactly the requested rights.
        assert!(entry.config & READ != 0);
        assert!((entry.config & WRITE != 0) == matches!(access, Access::ReadWrite));
        assert!((entry.config & EXECUTE != 0) == matches!(access, Access::ReadExecute));
    }

    // MODEL-CHECKS: REQ-MPU-002
    #[kani::proof]
    fn no_region_is_writable_and_executable() {
        if let Some(entry) = encode_region(kani::any(), kani::any(), any_access()) {
            assert!(entry.config & (WRITE | EXECUTE) != (WRITE | EXECUTE));
        }
    }
}
