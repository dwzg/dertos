//! The PMP registers. This is the part that only runs on the processor; the
//! values it writes are computed in the parent module.

use core::arch::asm;

use super::Protection;

impl Protection {
    /// Gives user mode access to these regions and to nothing else.
    ///
    /// The entries are off while their addresses change, so no half-written
    /// set is ever in force.
    ///
    /// # Safety
    ///
    /// Must be called in machine mode, by the kernel, with the regions of
    /// the task that runs next.
    pub unsafe fn load(&self) {
        let [first, second, third, fourth] = self.addresses;
        // SAFETY: these are the PMP registers, which only the kernel uses.
        // The entries restrict user mode; machine mode is not affected,
        // because no entry is locked.
        unsafe {
            asm!(
                "csrw pmpcfg0, zero",
                "csrw pmpaddr0, {first}",
                "csrw pmpaddr1, {second}",
                "csrw pmpaddr2, {third}",
                "csrw pmpaddr3, {fourth}",
                "csrw pmpcfg0, {config}",
                first = in(reg) first,
                second = in(reg) second,
                third = in(reg) third,
                fourth = in(reg) fourth,
                config = in(reg) self.config,
                options(nomem, nostack),
            );
        }
    }

    /// Whether the registers still hold these regions, as
    /// [`Protection::load`] left them, and no entry besides is on: those
    /// that no task uses were turned off at reset and are never written
    /// again.
    ///
    /// # Safety
    ///
    /// Must be called in machine mode, by the kernel.
    // IMPLEMENTS: REQ-MPU-006
    pub unsafe fn held(&self) -> bool {
        let (config, first, second, third, fourth, others): (u32, u32, u32, u32, u32, u32);
        // SAFETY: reading these registers changes nothing.
        unsafe {
            asm!(
                "csrr {config}, pmpcfg0",
                "csrr {first}, pmpaddr0",
                "csrr {second}, pmpaddr1",
                "csrr {third}, pmpaddr2",
                "csrr {fourth}, pmpaddr3",
                "csrr {others}, pmpcfg1",
                "csrr {next}, pmpcfg2",
                "or {others}, {others}, {next}",
                "csrr {next}, pmpcfg3",
                "or {others}, {others}, {next}",
                config = out(reg) config,
                first = out(reg) first,
                second = out(reg) second,
                third = out(reg) third,
                fourth = out(reg) fourth,
                others = out(reg) others,
                next = out(reg) _,
                options(nomem, nostack),
            );
        }
        let addresses = [first, second, third, fourth];
        *self == Self { config, addresses } && others == 0
    }
}
