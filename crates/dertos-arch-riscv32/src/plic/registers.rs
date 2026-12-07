//! The registers of the interrupt controller. This is the part that only
//! runs on the processor; the arithmetic it relies on is in the parent
//! module.

use dertos_kernel::Mirror;

use super::bit_of;

// Where the registers are, in bytes from the start. The kernel is the
// first of those that the controller interrupts: machine mode of the first
// processor.
/// The priority of each source, a word each.
const PRIORITY: usize = 0;
/// A bit for each source: whether it interrupts the kernel.
const ENABLE: usize = 0x2000;
/// The priority that a source must exceed to interrupt the kernel.
const THRESHOLD: usize = 0x20_0000;
/// Read: the source that interrupts, which is held back from then on.
/// Written: the source that is no longer held back.
const CLAIM: usize = 0x20_0004;

/// The interrupt lines of devices.
#[derive(Clone, Copy)]
pub struct Plic {
    base: *mut u32,
}

/// The address of the PLIC, inverted.
impl Mirror for Plic {
    type Image = usize;

    fn mirror(self) -> usize {
        !self.base.addr()
    }
}

impl Plic {
    /// Creates the interrupt lines of the controller at address `base`.
    ///
    /// # Safety
    ///
    /// A PLIC must be at `base`, and nothing else may use it.
    pub const unsafe fn new(base: usize) -> Self {
        Self {
            base: base as *mut u32,
        }
    }

    /// Returns the interrupt line that interrupts the kernel, which the
    /// controller holds back from now on. `None` if no line does.
    // IMPLEMENTS: REQ-IRQ-004
    pub fn claim(&mut self) -> Option<u32> {
        // SAFETY: `new` guarantees that the register is here.
        let line = unsafe { self.base.byte_add(CLAIM).read_volatile() };
        (line != 0).then_some(line)
    }

    /// Lets the interrupt `line` interrupt the kernel, if there is such a
    /// line: gives it a priority above the threshold, enables it, and
    /// tells the controller that it is no longer held back.
    // IMPLEMENTS: REQ-IRQ-004
    pub fn enable(&mut self, line: u32) {
        let Some((register, bit)) = bit_of(line) else {
            return;
        };
        // SAFETY: `new` guarantees that the registers are here, and
        // `bit_of` returns only sources that a controller can have. The
        // kernel runs with interrupts off, so nothing happens in between.
        unsafe {
            let priority = self.base.byte_add(PRIORITY).add(line as usize);
            let enable = self.base.byte_add(ENABLE).add(register);
            priority.write_volatile(1);
            enable.write_volatile(enable.read_volatile() | bit);
            self.base.byte_add(THRESHOLD).write_volatile(0);
            self.base.byte_add(CLAIM).write_volatile(line);
        }
    }
}
