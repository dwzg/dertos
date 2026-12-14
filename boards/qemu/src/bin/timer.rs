//! Scenario, on the device only: an interrupt finds its task waiting, once
//! while the processor sleeps and once while another task computes.
//!
//! `driver` has a timer of the chip. It starts it, waits for its interrupt
//! and is woken by it at 5.5 ms, when nothing runs. It starts it again;
//! from 10 ms on `worker` computes without asking the kernel for anything,
//! and at 15.5 ms the interrupt takes the processor from it. When `driver`
//! has stopped, `worker` computes on, and its result must be right. In the
//! scenario `irq` the driver still runs when its interrupt comes. The tasks
//! are the programs `timer-*` in `tasks/`.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call"
)]

dertos_board_qemu::scenario!("timer");
