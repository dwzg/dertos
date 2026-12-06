//! ARMv8-M memory protection unit (PMSAv8), as found on the Cortex-M33.
//!
//! A region is described by two registers:
//!
//! - `RBAR`: base address in bits 31:5, shareability in 4:3, access
//!   permissions in 2:1, execute-never in bit 0.
//! - `RLAR`: limit address in bits 31:5, attribute index in 3:1, enable in
//!   bit 0. Bit 4 is reserved on the Cortex-M33 and written as zero.
//!
//! The region covers every address from `RBAR & !0x1F` up to and including
//! `RLAR | 0x1F`, so regions are multiples of 32 bytes.

/// Smallest region size and alignment in bytes.
pub const GRANULE: u32 = 32;

/// Number of memory attribute slots (`MAIR0` and `MAIR1` hold four each).
pub const ATTR_SLOTS: u8 = 8;

const ADDR_MASK: u32 = !(GRANULE - 1);
const RBAR_READ_ONLY: u32 = 1 << 2;
const RBAR_UNPRIVILEGED: u32 = 1 << 1;
const RBAR_EXECUTE_NEVER: u32 = 1;
const RLAR_ATTR_SHIFT: u32 = 1;
const RLAR_ENABLE: u32 = 1;

use dertos_kernel::config::{Access, Region};

use super::Protection;

/// The register pair that programs one MPU region.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RegionRegs {
    /// Value for the `MPU_RBAR` register.
    pub rbar: u32,
    /// Value for the `MPU_RLAR` register.
    pub rlar: u32,
}

/// Computes the register values that grant an unprivileged task `access` to
/// the `size` bytes starting at `base`. `attr_index` selects the memory
/// attribute slot.
///
/// Returns `None` if the request cannot be represented exactly: `size` is
/// zero, `base` or `size` is not a multiple of [`GRANULE`], the region would
/// extend past the end of the address space, or `attr_index` is not below
/// [`ATTR_SLOTS`]. The function never rounds a region, because rounding would
/// grant access to memory that was not requested.
// IMPLEMENTS: REQ-MPU-001
pub fn encode_region(base: u32, size: u32, access: Access, attr_index: u8) -> Option<RegionRegs> {
    if !base.is_multiple_of(GRANULE) || !size.is_multiple_of(GRANULE) || attr_index >= ATTR_SLOTS {
        return None;
    }
    let last = base.checked_add(size.checked_sub(1)?)?;
    let permissions = RBAR_UNPRIVILEGED
        | match access {
            Access::ReadOnly => RBAR_READ_ONLY | RBAR_EXECUTE_NEVER,
            Access::ReadWrite => RBAR_EXECUTE_NEVER,
            Access::ReadExecute => RBAR_READ_ONLY,
        };
    Some(RegionRegs {
        rbar: base | permissions,
        rlar: (last & ADDR_MASK) | (u32::from(attr_index) << RLAR_ATTR_SHIFT) | RLAR_ENABLE,
    })
}

/// The regions of task `tid` as the registers hold them. `None` if one
/// cannot be represented exactly, or if there are too many.
///
/// Regions of one task must not overlap: the processor faults on an address
/// that two regions cover.
pub fn protect(regions: &[Region], tid: usize) -> Option<Protection> {
    Protection::new(regions, tid, |region| {
        let regs = encode_region(region.base, region.size, region.access, 0)?;
        Some([regs.rbar, regs.rlar])
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use dertos_kernel::config::Owner;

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
        let stack = encode_region(0x2000_0000, 0x400, Access::ReadWrite, 0).unwrap();
        let code = encode_region(0x0800_0000, 0x400, Access::ReadExecute, 0).unwrap();
        let expected = [
            [stack.rbar, stack.rlar],
            [code.rbar, code.rlar],
            [0, 0],
            [0, 0],
        ];
        assert_eq!(
            protect(&regions, 0).map(|protection| protection.0),
            Some(expected)
        );
        // A region that the unit cannot express is refused, not rounded.
        let odd = [Region {
            size: 0x3F0,
            ..regions[0]
        }];
        assert_eq!(protect(&odd, 0), None);
    }

    // TESTS: REQ-MPU-001
    #[test]
    fn encodes_read_write_data_region() {
        let regs = encode_region(0x2000_0000, 0x400, Access::ReadWrite, 1).unwrap();
        assert_eq!(regs.rbar, 0x2000_0000 | 0b011);
        assert_eq!(regs.rlar, 0x2000_03E0 | (1 << 1) | 1);
    }

    // TESTS: REQ-MPU-001
    #[test]
    fn encodes_read_execute_code_region() {
        let regs = encode_region(0x0800_0000, 0x1_0000, Access::ReadExecute, 0).unwrap();
        assert_eq!(regs.rbar, 0x0800_0000 | 0b110);
        assert_eq!(regs.rlar, 0x0800_FFE0 | 1);
    }

    // TESTS: REQ-MPU-001
    #[test]
    fn encodes_read_only_region() {
        let regs = encode_region(0x0801_0000, 32, Access::ReadOnly, 0).unwrap();
        assert_eq!(regs.rbar, 0x0801_0000 | 0b111);
    }

    // TESTS: REQ-MPU-002
    #[test]
    fn no_kind_of_access_is_writable_and_executable() {
        for access in [Access::ReadOnly, Access::ReadWrite, Access::ReadExecute] {
            let regs = encode_region(0x2000_0000, 0x400, access, 0).unwrap();
            let (read_only, execute_never) = (regs.rbar & (1 << 2) != 0, regs.rbar & 1 != 0);
            assert!(read_only || execute_never);
        }
    }

    // TESTS: REQ-MPU-001
    #[test]
    fn region_may_end_at_top_of_address_space() {
        let regs = encode_region(0xFFFF_FFE0, 32, Access::ReadWrite, 0).unwrap();
        assert_eq!(regs.rlar & ADDR_MASK, 0xFFFF_FFE0);
    }

    // TESTS: REQ-MPU-001
    #[test]
    fn rejects_requests_that_cannot_be_exact() {
        let rw = Access::ReadWrite;
        assert_eq!(encode_region(0x2000_0000, 0, rw, 0), None);
        assert_eq!(encode_region(0x2000_0010, 32, rw, 0), None);
        assert_eq!(encode_region(0x2000_0000, 48, rw, 0), None);
        assert_eq!(encode_region(0xFFFF_FFE0, 64, rw, 0), None);
        assert_eq!(encode_region(0x2000_0000, 32, rw, 8), None);
    }
}

/// Model-checked proof (run with `cargo kani`).
///
/// The harness decodes the registers the way the hardware does and checks
/// the result against the request, for every possible input.
#[cfg(kani)]
mod proofs {
    use super::*;

    // MODEL-CHECKS: REQ-MPU-001
    #[kani::proof]
    fn encode_region_is_exact() {
        let base: u32 = kani::any();
        let size: u32 = kani::any();
        let attr_index: u8 = kani::any();
        let access = match kani::any::<u8>() % 3 {
            0 => Access::ReadOnly,
            1 => Access::ReadWrite,
            _ => Access::ReadExecute,
        };

        let end = base as u64 + size as u64;
        let representable =
            size != 0 && base % 32 == 0 && size % 32 == 0 && end <= 1 << 32 && attr_index < 8;

        let Some(regs) = encode_region(base, size, access, attr_index) else {
            assert!(!representable);
            return;
        };
        assert!(representable);

        // The address range, decoded as the hardware decodes it.
        assert!((regs.rbar & !0x1F) as u64 == base as u64);
        assert!((regs.rlar | 0x1F) as u64 + 1 == end);

        // Enabled, reserved bit clear, non-shareable, right attribute slot.
        assert!(regs.rlar & 1 == 1);
        assert!(regs.rlar & (1 << 4) == 0);
        assert!((regs.rbar >> 3) & 0b11 == 0);
        assert!((regs.rlar >> 1) & 0b111 == attr_index as u32);

        // Permissions: unprivileged access allowed, and exactly the
        // requested rights.
        let read_only = regs.rbar & (1 << 2) != 0;
        let execute_never = regs.rbar & 1 != 0;
        assert!(regs.rbar & (1 << 1) != 0);
        assert!(read_only == !matches!(access, Access::ReadWrite));
        assert!(execute_never == !matches!(access, Access::ReadExecute));
    }

    // MODEL-CHECKS: REQ-MPU-002
    #[kani::proof]
    fn no_region_is_writable_and_executable() {
        let access = match kani::any::<u8>() % 3 {
            0 => Access::ReadOnly,
            1 => Access::ReadWrite,
            _ => Access::ReadExecute,
        };
        if let Some(regs) = encode_region(kani::any(), kani::any(), access, kani::any()) {
            let read_only = regs.rbar & (1 << 2) != 0;
            let execute_never = regs.rbar & 1 != 0;
            assert!(read_only || execute_never);
        }
    }
}
