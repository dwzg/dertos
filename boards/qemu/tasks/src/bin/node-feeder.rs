//! Task `feeder` of the reference application, the scenario `node`: feeds
//! the watchdog as long as the measurer measures and the clocks agree.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_qemu_counter::count;
use dertos_qemu_tasks::clocks::agree;
use dertos_qemu_tasks::node::{MEASURED, PERIOD};
use dertos_qemu_tasks::receive_until_ms;
use dertos_user::{Received, stop};

dertos_user::task!(main);

/// The time that the watchdog may go without being fed, and the earliest
/// time at which it may be fed again, in milliseconds: twice the period,
/// and half of it.
const TIMEOUT: u16 = PERIOD * 2;
const EARLIEST: u16 = PERIOD / 2;

// IMPLEMENTS: REQ-APP-001
/// At the end of each period by the kernel's clock, feeds the watchdog if
/// the measurer has given a sign of life in the period and the counter of
/// the watchdog's oscillator has counted about as long. Otherwise it stops,
/// and its system says that this means the safe state.
fn main() -> ! {
    dertos_qemu_watchdog::start(TIMEOUT, EARLIEST);
    dertos_qemu_counter::start();
    let mut last = count();
    let mut due = 0_u64;
    loop {
        due = due.saturating_add(u64::from(PERIOD));
        let mut alive = false;
        // Nothing sends to this task: it waits for notifications only.
        while let Some(Received::Notifications(bits)) = receive_until_ms(due) {
            alive |= bits & MEASURED != 0;
        }
        let now = count();
        if !alive || !agree(now.wrapping_sub(last), PERIOD) {
            stop()
        }
        last = now;
        dertos_qemu_watchdog::feed();
    }
}
