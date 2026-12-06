//! Semihosting: console output and exit through the debugger or emulator.
//!
//! Used by the QEMU boards for test output. Not for production: without a
//! debugger attached the breakpoint instruction faults.

#![no_std]
#![cfg(any(target_arch = "arm", target_arch = "riscv32"))]
#![allow(
    unsafe_code,
    reason = "A semihosting call is a breakpoint instruction, which needs inline assembly"
)]

use core::arch::asm;
use core::fmt;

const SYS_WRITEC: u32 = 0x03;
const SYS_EXIT: u32 = 0x18;
const EXIT_SUCCESS: u32 = 0x20026;
const EXIT_FAILURE: u32 = 0x20023;

/// Asks the host to carry out `operation` on `parameter`.
#[cfg(target_arch = "arm")]
fn call(operation: u32, parameter: u32) {
    // SAFETY: `bkpt 0xAB` is the Arm semihosting call. The host reads the
    // operation from r0 and its parameter from r1, and returns its result in
    // r0. It touches no other state.
    unsafe {
        asm!("bkpt 0xAB", inout("r0") operation => _, in("r1") parameter, options(nostack));
    }
}

/// Asks the host to carry out `operation` on `parameter`.
#[cfg(target_arch = "riscv32")]
fn call(operation: u32, parameter: u32) {
    // SAFETY: this sequence of three uncompressed instructions is the RISC-V
    // semihosting call; the alignment keeps it within one page, as the host
    // requires. The host reads the operation from a0 and its parameter from
    // a1, and returns its result in a0. It touches no other state.
    unsafe {
        asm!(
            ".balign 16",
            ".option push",
            ".option norvc",
            "slli x0, x0, 0x1f",
            "ebreak",
            "srai x0, x0, 7",
            ".option pop",
            inout("a0") operation => _,
            in("a1") parameter,
            options(nostack),
        );
    }
}

/// Writes text to the host's console.
pub struct Console;

impl fmt::Write for Console {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        for byte in text.bytes() {
            call(SYS_WRITEC, (&raw const byte) as u32);
        }
        Ok(())
    }
}

/// Ends the emulation, reporting success or failure to the host.
pub fn exit(success: bool) -> ! {
    loop {
        call(SYS_EXIT, if success { EXIT_SUCCESS } else { EXIT_FAILURE });
    }
}
