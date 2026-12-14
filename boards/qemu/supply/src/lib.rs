//! The supply monitor of the STM32U575, for the task that its system gives
//! the device `supply` to (ADR 0042).
//!
//! The board has the chip compare its supply with a voltage and raise an
//! interrupt when the supply falls below it. The kernel notifies the task
//! that has the device. All that the task has to do is wait for that and do
//! what its system has to do before the supply is gone: to stop, if its
//! description says that its fault means the safe state. So this library
//! has nothing for it but a way to try it.
//!
//! The device is the line between the monitor and the interrupt (EXTI,
//! RM0456), not the monitor: its settings share their registers with those
//! of the voltage that the processor runs on, which no task may change.
//!
//! A task contains no unsafe code (ADR 0014), and a register is not
//! reached without. So this library does it for the task, behind a function
//! that is safe to call: the addresses that it uses are registers of the
//! line and no memory of any program. The kernel stops a task that calls it
//! without having been given the device.

#![no_std]
#![allow(
    unsafe_code,
    reason = "A register of a device is read and written through a pointer"
)]
#![cfg(target_arch = "arm")]

// `BASE`.
include!(concat!(env!("OUT_DIR"), "/supply.rs"));

/// The registers, by their place in words: what raises a line by software,
/// and which lines were raised. And the line of the supply monitor.
const RAISE: usize = 2;
const RAISED: usize = 3;
const SUPPLY: u32 = 1 << 16;

/// How often the line is looked at before it counts as dead.
const LOOKS: u32 = 1000;

/// Raises the interrupt as the monitor does when the supply falls, and
/// returns when the line has been raised, or is dead.
pub fn pretend() {
    let registers = BASE as *mut u32;
    // SAFETY: registers of the line; see the crate.
    unsafe {
        core::ptr::write_volatile(registers.wrapping_add(RAISE), SUPPLY);
        for _ in 0..LOOKS {
            if core::ptr::read_volatile(registers.wrapping_add(RAISED)) & SUPPLY != 0 {
                return;
            }
        }
    }
}
