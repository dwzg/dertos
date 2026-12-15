//! What the tasks of the scenarios have in common.
//!
//! Each task of each scenario is a program in `src/bin`, named
//! `<scenario>-<task>`: linked on its own into the memory that the
//! scenario's system (`../systems`) gives it, and started by the kernel
//! image of the scenario.

#![no_std]
#![forbid(unsafe_code)]
#![cfg(any(target_arch = "arm", target_arch = "riscv32"))]

use dertos_qemu_uart::{LINE, acknowledge, send};
use dertos_user::{Message, Received, enable, receive, receive_until, sleep_until, stop};

/// The tasks of the scenario `ipc`, as its system numbers them.
pub mod ipc {
    include!(concat!(env!("OUT_DIR"), "/ipc.rs"));
}

/// The tasks of the scenario `keys`, as its system numbers them, and the
/// time in which each of them does one thing, in milliseconds: computing a
/// tag takes a millisecond on the device and next to nothing in an
/// emulator, so each computes, and then waits for the next slot to act.
pub mod keys {
    include!(concat!(env!("OUT_DIR"), "/keys.rs"));

    /// The time from one step of the scenario to the next.
    pub const SLOT: u64 = 10;
}

/// The tasks of the scenario `irq`, as its system numbers them, and the
/// notification that the interrupt of the UART sets for the driver.
pub mod irq {
    include!(concat!(env!("OUT_DIR"), "/irq.rs"));

    /// The UART has sent a byte.
    pub const SENT: u32 = 0b1;
}

/// The tasks of the scenario `supervisor`, as its system numbers them, and
/// the notification that a fault of `flaky` sets for its supervisor.
pub mod supervisor {
    include!(concat!(env!("OUT_DIR"), "/supervisor.rs"));

    /// `flaky` has faulted.
    pub const FLAKY_FAULTED: u32 = 0b01;
}

/// The tasks of the scenario `sleep`, as its system numbers them, and the
/// notification that tells a task to stop.
pub mod sleep {
    include!(concat!(env!("OUT_DIR"), "/sleep.rs"));

    /// Enough waited.
    pub const DONE: u32 = 0b1;
}

/// The tasks of the scenario `budget`, as its system numbers them, and the
/// notification that a fault of `hog` sets for its supervisor.
pub mod budget {
    include!(concat!(env!("OUT_DIR"), "/budget.rs"));

    /// `hog` has faulted.
    pub const HOG_FAULTED: u32 = 0b1;
}

/// The tasks of the scenario `timeout`, as its system numbers them, and
/// the notification that is the sign of life of `sensor`.
pub mod timeout {
    include!(concat!(env!("OUT_DIR"), "/timeout.rs"));

    /// `sensor` is alive.
    pub const BEAT: u32 = 0b1;
}

/// What the two systems of the scenario `update` share: the notification
/// that the interrupt of the UART sets for the task that speaks.
pub mod update {
    /// The UART has sent a byte.
    pub const SENT: u32 = 0b1;
}

/// The tasks of the scenario `notify`, as its system numbers them.
pub mod notify {
    include!(concat!(env!("OUT_DIR"), "/notify.rs"));
}

/// The tasks of the scenario `watchdog`, as its system numbers them, and
/// what its `feeder` and that of the scenario `window` do.
#[cfg(feature = "device")]
pub mod watchdog {
    include!(concat!(env!("OUT_DIR"), "/watchdog.rs"));

    use dertos_user::{Received, stop};

    /// The sign of life of `worker`.
    pub const ALIVE: u32 = 0b1;

    /// How often `worker` shows a sign of life, in milliseconds.
    pub const PERIOD: u64 = 20;

    /// How long a sign of life may be late.
    const GRACE: u64 = 10;

    /// The time that the watchdog may go without being fed, and the
    /// earliest time at which it may be fed again, in milliseconds.
    const TIMEOUT: u16 = 100;
    const EARLIEST: u16 = 10;

    /// Starts the watchdog and feeds it at each of the first `signs` signs
    /// of life of `worker` that come in time. At the first that does not,
    /// the task stops, and the watchdog is fed no more.
    pub fn feed(signs: usize) {
        dertos_qemu_watchdog::start(TIMEOUT, EARLIEST);
        let mut due = 0_u64;
        for _ in 0..signs {
            due = due.saturating_add(PERIOD);
            match crate::receive_until_ms(due.saturating_add(GRACE)) {
                Some(Received::Notifications(ALIVE)) => dertos_qemu_watchdog::feed(),
                _ => stop(),
            }
        }
    }
}

/// What the interrupt of the supply monitor sets for the `guard` of the
/// scenario `supply`.
#[cfg(feature = "device")]
pub mod supply {
    /// The supply has fallen.
    pub const LOW: u32 = 0b1;
}

/// What the interrupt of the timer sets for the `driver` of the scenario
/// `timer`.
#[cfg(feature = "device")]
pub mod timer {
    /// The time is over.
    pub const ELAPSED: u32 = 0b1;
}

/// What the task of the scenario `clocks` does.
#[cfg(feature = "device")]
pub mod clocks {
    /// Whether `counted` thousandths of a second of the watchdog's
    /// oscillator can be `expected` of the kernel's clock: no more than a
    /// tenth apart. The oscillator is exact to a few percent.
    #[must_use]
    pub fn agree(counted: u16, expected: u16) -> bool {
        counted.abs_diff(expected) <= expected / 10
    }
}

/// The tasks of the scenario `modbus`, as its system numbers them, and what
/// its slave and the master on the line agree on (ADR 0048).
#[cfg(feature = "device")]
pub mod modbus {
    include!(concat!(env!("OUT_DIR"), "/modbus.rs"));

    use dertos_user::Message;

    /// The interrupt of the UART: a frame has ended.
    pub const HEARD: u32 = 0b1;

    /// The address of the slave on the line.
    pub const ADDRESS: u8 = 17;

    /// The silence that ends a frame, in bits: 1.75 milliseconds, which
    /// the standard sets for every rate above 19 200 bits a second, at the
    /// 230 400 of the device.
    pub const SILENCE: u32 = 404;

    /// How many frames the slave hears before the scenario ends.
    pub const FRAMES: usize = 7;

    /// What the measurer is asked.
    pub const MEASURE: Message = [1, 0, 0, 0];
}

/// The tasks of the scenario `window`, as its system numbers them.
#[cfg(feature = "device")]
pub mod window {
    include!(concat!(env!("OUT_DIR"), "/window.rs"));
}

/// What the task that has the device's key does (ADR 0047): makes the key
/// ready, then answers each message with its tag, until one tells it to
/// stop.
pub fn keep() -> ! {
    let key = dertos_core::hmac::keyed(&dertos_qemu_keys::key());
    loop {
        // No task may notify this one.
        let Received::Message { from, message } = receive() else {
            stop()
        };
        if message == QUIT {
            stop()
        }
        dertos_user::reply(from, dertos_qemu_keys::tag(&key, from, message));
    }
}

/// Clock ticks per second; the clock rate differs between machines.
const CLOCK_HZ: u64 = match u64::from_str_radix(env!("CLOCK_HZ"), 10) {
    Ok(hz) => hz,
    Err(_) => panic!("CLOCK_HZ is a number"),
};

/// The first tick of the clock at or after `ms` milliseconds: on the
/// device a millisecond is no whole number of ticks. The division is long
/// division one bit at a time: the library's division of 64-bit numbers is
/// not certified (ADR 0033).
fn ticks(ms: u64) -> u64 {
    let dividend = ms.saturating_mul(CLOCK_HZ).saturating_add(999);
    let (mut quotient, mut rest) = (0_u64, 0_u64);
    for bit in (0..u64::BITS).rev() {
        // `rest` is less than 1000, so it keeps its top bit free.
        rest = rest << 1 | (dividend >> bit) & 1;
        quotient <<= 1;
        if rest >= 1000 {
            rest = rest.wrapping_sub(1000);
            quotient |= 1;
        }
    }
    quotient
}

/// Sleeps until the kernel's time reaches `ms` milliseconds.
pub fn sleep_until_ms(ms: u64) {
    sleep_until(ticks(ms));
}

/// Waits for a message or for notifications, but no longer than until the
/// kernel's time reaches `ms` milliseconds.
pub fn receive_until_ms(ms: u64) -> Option<Received> {
    receive_until(ticks(ms))
}

/// Sleeps until the end of each of `rounds` periods of `period_ms`
/// milliseconds, then stops.
pub fn periodic(period_ms: u64, rounds: u64) -> ! {
    for round in 0..rounds {
        sleep_until_ms(round.saturating_add(1).saturating_mul(period_ms));
    }
    stop()
}

/// What a task that does nothing wrong does: sleeps twice and stops.
pub fn survive() -> ! {
    periodic(10, 2)
}

/// What a misbehaving task does if nothing stopped it: it shows up in the
/// output, a second later.
pub fn survived() -> ! {
    periodic(1000, 1)
}

/// What a task does that finds something other than it must: the same.
pub fn check(holds: bool) {
    if !holds {
        survived()
    }
}

/// Prints `text` through the UART, for a task that has it and is notified
/// of its interrupt with `sent`.
pub fn print(text: &str, sent: u32) {
    for byte in text.bytes() {
        send(byte);
        check(matches!(receive(), Received::Notifications(bits) if bits == sent));
        acknowledge();
        enable(LINE);
    }
}

/// The message over which the server of the scenario `ipc` stops, without
/// an answer.
pub const QUIT: Message = [u32::MAX; 4];

/// What that server answers the `count`th message it takes with: a
/// message that depends on each word of it, and on the count.
pub fn answer(message: Message, count: u32) -> Message {
    message.map(|word| word.wrapping_add(count))
}
