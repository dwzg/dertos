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
}
