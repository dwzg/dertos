//! Task `overflows` of the scenario `isolation`.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_tasks::survived;

dertos_user::task!(main);

/// Uses more stack than it has, which needs no unsafe code. Below its
/// stack lies memory that is not its own.
fn main() -> ! {
    fn deeper(above: &[u32; 16]) -> u32 {
        // Every word of the frame is read in the next, so the compiler
        // keeps each frame whole.
        let mut frame = *above;
        for word in &mut frame {
            *word = word.wrapping_add(1);
        }
        deeper(&frame) ^ frame[15]
    }
    let _ = deeper(&[0; 16]);
    survived()
}
