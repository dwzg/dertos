//! Task `overflows` of the scenario `isolation`.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use core::hint::black_box;

use dertos_qemu_tasks::survived;

dertos_user::task!(main);

/// Uses more stack than it has, which needs no unsafe code. Below its
/// stack lies memory that is not its own.
fn main() -> ! {
    #[expect(
        unconditional_recursion,
        reason = "the point: the task is stopped when it has used up its stack"
    )]
    fn deeper(above: &[u32; 16]) -> u32 {
        let frame = black_box([above[0]; 16]);
        deeper(&frame) ^ frame[15]
    }
    black_box(deeper(&[0; 16]));
    survived()
}
