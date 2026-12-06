//! Task `survivor` of the scenario `isolation`.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

dertos_user::task!(main);

/// Does nothing wrong: sleeps twice and stops.
fn main() -> ! {
    dertos_qemu_tasks::survive()
}
