//! Task `worker` of the scenario `supply`: would run on when the supply
//! has fallen.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

dertos_user::task!(main);

fn main() -> ! {
    dertos_qemu_tasks::periodic(10, 5)
}
