//! The registers of the interrupt controller. This is the part that only
//! runs on the processor; the arithmetic it relies on is in the parent
//! module.

use dertos_kernel::Mirror;

use super::{active_line, bit_of};

/// The interrupt control and state register.
const ICSR: *const u32 = 0xE000_ED04 as *const u32;
// A bit for each line, 32 in each register: written as one, it enables the
// line, disables it, or takes back that it is pending.
const ISER: *mut u32 = 0xE000_E100 as *mut u32;
const ICER: *mut u32 = 0xE000_E180 as *mut u32;
const ICPR: *mut u32 = 0xE000_E280 as *mut u32;

/// The interrupt lines of devices. There is nothing to keep of them.
#[derive(Clone, Copy)]
pub struct Nvic;

impl Mirror for Nvic {
    type Image = ();

    fn mirror(self) {}
}

impl Nvic {
    /// The interrupt line whose handler runs, left as it is. `None` if what
    /// runs is not the handler of a line.
    pub fn active(&self) -> Option<u32> {
        // SAFETY: as in `claim`.
        active_line(unsafe { core::ptr::read_volatile(ICSR) })
    }

    /// Disables the interrupt line whose handler runs, and returns it.
    /// `None` if what runs is not the handler of a line.
    // IMPLEMENTS: REQ-IRQ-004
    pub fn claim(&mut self) -> Option<u32> {
        // SAFETY: this register is present on every Cortex-M and readable
        // in privileged mode, in which the kernel runs.
        let line = active_line(unsafe { core::ptr::read_volatile(ICSR) })?;
        let (register, bit) = bit_of(line)?;
        // SAFETY: `bit_of` returns a register that exists; writing a one
        // disables that line and changes nothing else.
        unsafe { core::ptr::write_volatile(ICER.add(register), bit) };
        Some(line)
    }

    /// Enables the interrupt `line`, if there is such a line.
    ///
    /// A line stays pending when its device has taken the interrupt back
    /// while the line was disabled. That is forgotten first: the processor
    /// keeps the line pending if the device still raises it.
    // IMPLEMENTS: REQ-IRQ-004
    pub fn enable(&mut self, line: u32) {
        let Some((register, bit)) = bit_of(line) else {
            return;
        };
        // SAFETY: as in `claim`; writing a one to these takes back that
        // the line is pending, and enables it.
        unsafe {
            core::ptr::write_volatile(ICPR.add(register), bit);
            core::ptr::write_volatile(ISER.add(register), bit);
        }
    }
}
