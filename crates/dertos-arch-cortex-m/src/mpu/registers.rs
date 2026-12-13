//! The registers of the memory protection unit. This is the part that only
//! runs on the processor; the values it writes are computed in the parent
//! module and its encoders.

use super::Protection;

const CTRL: *mut u32 = 0xE000_ED94 as *mut u32;
const RNR: *mut u32 = 0xE000_ED98 as *mut u32;
const RBAR: *mut u32 = 0xE000_ED9C as *mut u32;
/// `MPU_RASR` on ARMv7-M, `MPU_RLAR` on ARMv8-M.
const RASR_OR_RLAR: *mut u32 = 0xE000_EDA0 as *mut u32;
#[cfg(armv8m)]
const MAIR0: *mut u32 = 0xE000_EDC0 as *mut u32;

const CTRL_OFF: u32 = 0;
/// The unit is on, and privileged code keeps the default memory map
/// wherever no region applies.
const CTRL_ON: u32 = 1 | 1 << 2;

/// Attribute slot 0, which every region uses: normal memory, not cached.
#[cfg(armv8m)]
const MAIR0_NORMAL: u32 = 0x44;

impl Protection {
    /// Gives unprivileged code access to these regions and to nothing else.
    ///
    /// The unit is off while its regions change, so the kernel never runs
    /// under a half-written set. Writing the control register every time
    /// also restores it, should it have been corrupted. The return from the
    /// exception, which follows before any task runs, makes the processor
    /// apply the new settings.
    ///
    /// # Safety
    ///
    /// Must be called in privileged mode, by the kernel, with the regions of
    /// the task that runs next.
    pub unsafe fn load(&self) {
        // SAFETY: these are the registers of the protection unit, which only
        // the kernel uses. The regions restrict unprivileged code; the
        // kernel's own access outside them is unchanged.
        unsafe {
            core::ptr::write_volatile(CTRL, CTRL_OFF);
            for (number, [first, second]) in (0..).zip(self.0) {
                core::ptr::write_volatile(RNR, number);
                core::ptr::write_volatile(RBAR, first);
                core::ptr::write_volatile(RASR_OR_RLAR, second);
            }
            #[cfg(armv8m)]
            core::ptr::write_volatile(MAIR0, MAIR0_NORMAL);
            core::ptr::write_volatile(CTRL, CTRL_ON);
        }
    }
}
