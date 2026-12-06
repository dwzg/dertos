//! Task `executes` of the scenario `isolation`.

#![no_std]
#![no_main]
#![allow(unsafe_code, reason = "The forbidden call itself")]

use core::mem;

use dertos_qemu_tasks::survived;

dertos_user::task!(main);

#[cfg(target_arch = "arm")]
const RETURN: u16 = 0x4770; // bx lr
#[cfg(target_arch = "riscv32")]
const RETURN: u16 = 0x8082; // ret

/// Executes from its stack: an instruction that returns, which it has put
/// there itself.
fn main() -> ! {
    let code = [RETURN; 2];
    // The address is exposed, so the compiler must put the instructions
    // there before the call. Thumb code is called at its address plus one.
    let address = code.as_ptr().expose_provenance() | usize::from(cfg!(target_arch = "arm"));
    // SAFETY: none is needed, because the processor refuses to execute
    // there; if it did not, the call would return at once and the scenario
    // fail.
    let injected = unsafe { mem::transmute::<usize, extern "C" fn()>(address) };
    injected();
    survived()
}
