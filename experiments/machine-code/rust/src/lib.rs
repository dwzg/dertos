#![no_std]

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}

/// The core's function, kept as a symbol of its own for the experiment.
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn checksum_with(sum: u32, byte: u8) -> u32 {
    dertos_core::checksum::with(sum, byte)
}
