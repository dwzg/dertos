//! ARMv7-M memory protection unit (PMSAv7), as found on the Cortex-M4.
//!
//! A region is described by two registers:
//!
//! - `RBAR`: base address in bits 31:5. Bits 4:0 can select a region
//!   directly; they are written as zero, and the region number register is
//!   used instead.
//! - `RASR`: execute-never in bit 28, access permissions in 26:24, memory
//!   type in 21:16, sub-region disable in 15:8, size in 5:1, enable in
//!   bit 0.
//!
//! The region covers `2^(SIZE + 1)` bytes from the base address, which must
//! be a multiple of that size. The smallest region has 32 bytes.

use dertos_kernel::config::{Access, Region};

use super::Protection;

/// Smallest region size in bytes.
pub const MIN_SIZE: u32 = 32;

const RASR_EXECUTE_NEVER: u32 = 1 << 28;
/// Access permissions: read and write, or read only, at either privilege.
const RASR_READ_WRITE: u32 = 0b011 << 24;
const RASR_READ_ONLY: u32 = 0b110 << 24;
/// Memory type: normal memory, not shared.
const RASR_NORMAL: u32 = 1 << 17;
const RASR_SIZE_SHIFT: u32 = 1;
const RASR_ENABLE: u32 = 1;

/// The register pair that programs one MPU region.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RegionRegs {
    /// Value for the `MPU_RBAR` register.
    pub rbar: u32,
    /// Value for the `MPU_RASR` register.
    pub rasr: u32,
}

/// Computes the register values that grant an unprivileged task `access` to
/// the `size` bytes starting at `base`.
///
/// Returns `None` if the request cannot be represented exactly: `size` is
/// not a power of two, is below [`MIN_SIZE`], or `base` is not a multiple of
/// `size`. The function never rounds a region, because rounding would grant
/// access to memory that was not requested.
// IMPLEMENTS: REQ-MPU-003
// IMPLEMENTS: REQ-MPU-002
pub fn encode_region(base: u32, size: u32, access: Access) -> Option<RegionRegs> {
    if !size.is_power_of_two() || size < MIN_SIZE || !base.is_multiple_of(size) {
        return None;
    }
    // The size field holds the exponent of the size, less one.
    let size_field = size.trailing_zeros().checked_sub(1)?;
    let permissions = match access {
        Access::ReadOnly => RASR_READ_ONLY | RASR_EXECUTE_NEVER,
        Access::ReadWrite => RASR_READ_WRITE | RASR_EXECUTE_NEVER,
        Access::ReadExecute => RASR_READ_ONLY,
    };
    Some(RegionRegs {
        rbar: base,
        rasr: permissions | RASR_NORMAL | (size_field << RASR_SIZE_SHIFT) | RASR_ENABLE,
    })
}

/// The regions of task `tid` as the registers hold them. `None` if one
/// cannot be represented exactly, or if there are too many.
pub fn protect(regions: &[Region], tid: usize) -> Option<Protection> {
    Protection::new(regions, tid, |region| {
        let regs = encode_region(region.base, region.size, region.access)?;
        Some([regs.rbar, regs.rasr])
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use dertos_kernel::config::Owner;

    // TESTS: REQ-MPU-003
    #[test]
    fn encodes_read_write_data_region() {
        let regs = encode_region(0x2000_0000, 0x400, Access::ReadWrite).unwrap();
        assert_eq!(regs.rbar, 0x2000_0000);
        // Execute never, read and write, normal memory, 2^(9 + 1) bytes, on.
        assert_eq!(regs.rasr, 1 << 28 | 0b011 << 24 | 1 << 17 | 9 << 1 | 1);
    }

    // TESTS: REQ-MPU-003
    #[test]
    fn encodes_read_execute_code_region() {
        let regs = encode_region(0x0040_0000, 0x40_0000, Access::ReadExecute).unwrap();
        assert_eq!(regs.rbar, 0x0040_0000);
        assert_eq!(regs.rasr, 0b110 << 24 | 1 << 17 | 21 << 1 | 1);
    }

    // TESTS: REQ-MPU-003
    #[test]
    fn encodes_read_only_region() {
        let regs = encode_region(0x0801_0000, 32, Access::ReadOnly).unwrap();
        assert_eq!(regs.rasr, 1 << 28 | 0b110 << 24 | 1 << 17 | 4 << 1 | 1);
    }

    // TESTS: REQ-MPU-003
    #[test]
    fn the_largest_region_is_half_the_address_space() {
        let regs = encode_region(0x8000_0000, 0x8000_0000, Access::ReadOnly).unwrap();
        assert_eq!((regs.rasr >> 1) & 0x1F, 30);
        assert_eq!(regs.rbar, 0x8000_0000);
    }

    // TESTS: REQ-MPU-002
    #[test]
    fn no_kind_of_access_is_writable_and_executable() {
        for access in [Access::ReadOnly, Access::ReadWrite, Access::ReadExecute] {
            let regs = encode_region(0x2000_0000, 0x400, access).unwrap();
            let writable = (regs.rasr >> 24) & 0b111 == 0b011;
            let execute_never = regs.rasr & (1 << 28) != 0;
            assert!(!writable || execute_never);
        }
    }

    // TESTS: REQ-MPU-003
    #[test]
    fn rejects_requests_that_cannot_be_exact() {
        let rw = Access::ReadWrite;
        assert_eq!(encode_region(0x2000_0000, 0, rw), None);
        assert_eq!(encode_region(0x2000_0000, 16, rw), None);
        assert_eq!(encode_region(0x2000_0000, 48, rw), None);
        assert_eq!(encode_region(0x2000_0020, 64, rw), None);
        assert_eq!(
            encode_region(0x2000_0040, 64, rw).map(|regs| regs.rbar),
            Some(0x2000_0040)
        );
    }

    // TESTS: REQ-MPU-005
    #[test]
    fn the_regions_of_a_task_are_encoded_one_by_one() {
        let region = |tid, base, access| Region {
            owner: Owner::Task(tid),
            base,
            size: 0x400,
            access,
            shared: false,
        };
        let regions = [
            region(0, 0x2000_0000, Access::ReadWrite),
            region(1, 0x2000_0400, Access::ReadWrite),
            region(0, 0x0800_0000, Access::ReadExecute),
        ];
        let stack = encode_region(0x2000_0000, 0x400, Access::ReadWrite).unwrap();
        let code = encode_region(0x0800_0000, 0x400, Access::ReadExecute).unwrap();
        let expected = [
            [stack.rbar, stack.rasr],
            [code.rbar, code.rasr],
            [0, 0],
            [0, 0],
        ];
        assert_eq!(
            protect(&regions, 0).map(|protection| protection.0),
            Some(expected)
        );
        // A region that the unit cannot express is refused, not rounded.
        let odd = [Region {
            size: 0x300,
            ..regions[0]
        }];
        assert_eq!(protect(&odd, 0), None);
    }
}

/// Model-checked proof (run with `cargo kani`).
///
/// The harness decodes the registers the way the hardware does and checks
/// the result against the request, for every possible input.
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

    // MODEL-CHECKS: REQ-MPU-003
    #[kani::proof]
    fn encode_region_is_exact() {
        let (base, size): (u32, u32) = kani::any();
        let access = any_access();

        let representable = size.count_ones() == 1 && size >= 32 && base % size == 0;
        let Some(regs) = encode_region(base, size, access) else {
            assert!(!representable);
            return;
        };
        assert!(representable);

        // The address range, decoded as the hardware decodes it.
        let size_field = (regs.rasr >> 1) & 0x1F;
        assert!(size_field >= 4);
        assert!(1u64 << (size_field + 1) == size as u64);
        assert!(regs.rbar == base);
        // The base is a multiple of the size, and selects no region itself.
        assert!(regs.rbar as u64 % (1u64 << (size_field + 1)) == 0);
        assert!(regs.rbar & 0x1F == 0);

        // Enabled, every sub-region enabled, reserved bits clear.
        assert!(regs.rasr & 1 == 1);
        assert!((regs.rasr >> 8) & 0xFF == 0);
        assert!(regs.rasr & 0xE8C0_00C0 == 0);

        // Permissions: unprivileged access allowed, and exactly the
        // requested rights.
        let permissions = (regs.rasr >> 24) & 0b111;
        let execute_never = regs.rasr & (1 << 28) != 0;
        assert!(permissions == 0b011 || permissions == 0b110);
        assert!((permissions == 0b011) == matches!(access, Access::ReadWrite));
        assert!(execute_never == !matches!(access, Access::ReadExecute));
    }

    // MODEL-CHECKS: REQ-MPU-002
    #[kani::proof]
    fn no_region_is_writable_and_executable() {
        if let Some(regs) = encode_region(kani::any(), kani::any(), any_access()) {
            let writable = (regs.rasr >> 24) & 0b111 == 0b011;
            let execute_never = regs.rasr & (1 << 28) != 0;
            assert!(!writable || execute_never);
        }
    }
}
