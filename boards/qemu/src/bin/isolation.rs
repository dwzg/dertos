//! Scenario: tasks that reach for memory that is not theirs.
//!
//! Each of four tasks tries one way out of its own memory and must be
//! stopped at that instruction. A fifth, more critical one does nothing
//! wrong and must carry on as if nothing had happened.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call, and the forbidden accesses themselves"
)]
#![allow(
    clippy::arithmetic_side_effects,
    reason = "Overflow checks are on, so an overflow here fails the scenario"
)]

use core::hint::black_box;
use core::{mem, ptr};

use dertos_board_qemu::{Context, System, TICKS_PER_MS, stop};
use dertos_user::sleep_until;

// The tables of `systems/isolation.toml`: `TASKS`, `REGIONS` and `ENTRIES`.
include!(concat!(env!("OUT_DIR"), "/isolation/system.rs"));

static SYSTEM: System<{ TASKS.len() }> = System::new();

#[unsafe(no_mangle)]
extern "C" fn dertos_init() {
    // SAFETY: the reset code calls this once, before the first trap, and
    // the tables are the ones generated for this image.
    unsafe { SYSTEM.init(&TASKS, &REGIONS, ENTRIES) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn dertos_trap(code: u32, context: *mut Context) -> u32 {
    // SAFETY: only the trap handler calls this, with what `trap` requires.
    unsafe { SYSTEM.trap(code, context) }
}

/// Does nothing wrong: sleeps twice and stops.
extern "C" fn survivor() -> ! {
    sleep_until(10 * TICKS_PER_MS);
    sleep_until(20 * TICKS_PER_MS);
    stop()
}

// TESTS: REQ-MPU-005
// TESTS: REQ-PORT-001
/// Reads the first word above its own stack, which belongs to the task
/// before it. A region that is a little too large would let it.
extern "C" fn reads() -> ! {
    let stack = REGIONS[TASKS[1].stack];
    let above = (stack.base + stack.size) as *const u32;
    // SAFETY: none is needed, because the processor refuses the access; if
    // it did not, the scenario would fail.
    black_box(unsafe { ptr::read_volatile(above) });
    survived()
}

/// Writes to the kernel's memory: the middle of it, which nothing uses.
extern "C" fn writes() -> ! {
    let kernel = (REGIONS[0].base + REGIONS[0].size / 2) as *mut u32;
    // SAFETY: as in `reads`.
    unsafe { ptr::write_volatile(kernel, 0) };
    survived()
}

/// Executes from its stack: an instruction that returns, which it has put
/// there itself.
extern "C" fn executes() -> ! {
    #[cfg(target_arch = "arm")]
    const RETURN: u16 = 0x4770; // bx lr
    #[cfg(target_arch = "riscv32")]
    const RETURN: u16 = 0x8082; // ret

    let code = [RETURN; 2];
    // The address is exposed, so the compiler must put the instructions
    // there before the call. Thumb code is called at its address plus one.
    let address = code.as_ptr().expose_provenance() | usize::from(cfg!(target_arch = "arm"));
    // SAFETY: as in `reads`. Were the call allowed, it would return at once.
    let injected = unsafe { mem::transmute::<usize, extern "C" fn()>(address) };
    injected();
    survived()
}

/// Uses more stack than it has. Below its stack lies the kernel's memory.
extern "C" fn overflows() -> ! {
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

/// What a misbehaving task does if nothing stopped it.
fn survived() -> ! {
    sleep_until(1000 * TICKS_PER_MS);
    stop()
}
