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
/// a slave and the master on the line agree on (ADR 0048), and what the
/// slave and the measurer of that scenario and of the scenario `node` do.
#[cfg(feature = "device")]
pub mod modbus {
    include!(concat!(env!("OUT_DIR"), "/modbus.rs"));

    use dertos_modbus::{LONGEST, answer};
    use dertos_qemu_i2c::{read, write};
    use dertos_qemu_uart::{LINE, heard, listen};
    use dertos_qemu_update::this_start;
    use dertos_user::{Message, Received, enable, receive, send, stop};

    use crate::{QUIT, check};

    /// The interrupt of the UART: a frame has ended.
    pub const HEARD: u32 = 0b1;

    /// The address of the slave on the line.
    pub const ADDRESS: u8 = 17;

    /// The silence that ends a frame, in bits: 1.75 milliseconds, which
    /// the standard sets for every rate above 19 200 bits a second, at the
    /// 230 400 of the device.
    pub const SILENCE: u32 = 404;

    /// How many frames the slave hears before the scenario ends.
    pub const FRAMES: usize = 12;

    /// What the measurer is asked.
    pub const MEASURE: Message = [1, 0, 0, 0];

    /// How often the sensor is asked for what it measured before it counts
    /// as failed. It does not answer while it measures, for up to 9 ms, and
    /// a read that it does not answer takes a tenth of a millisecond.
    const TRIES: u32 = 1000;

    // TESTS: REQ-MOD-002
    // TESTS: REQ-BOOT-010
    /// What the slave does, which may send to `keeper` and `measurer`:
    /// listens on the line, keeps the challenge that the master writes into
    /// its two holding registers, and answers each frame that asks it for
    /// its input registers: a measurement of the sensor, the number of this
    /// start of the device, how many measurements it has answered with
    /// since, and the tag that the keeper of the key makes of those and the
    /// challenge. The numbers tell the answer from every earlier one of the
    /// device, and the challenge from every answer made before the master
    /// chose it. A start without a number has no measurements to give.
    /// After `FRAMES` frames it tells the other two to stop, and stops.
    pub fn serve(keeper: usize, measurer: usize) -> ! {
        let start = this_start();
        listen(SILENCE);
        let mut frame = [0; LONGEST];
        let mut challenge = [0; 2];
        let mut count = 0_u32;
        for _ in 0..FRAMES {
            check(matches!(receive(), Received::Notifications(HEARD)));
            let length = heard(&mut frame);
            enable(LINE);
            let request = length.and_then(|length| frame.get(..length));
            let answer = answer(request.unwrap_or(&[]), ADDRESS, &mut challenge, |held| {
                if start == 0 {
                    return None;
                }
                let [1, temperature, humidity, _] = send(measurer, MEASURE)? else {
                    return None;
                };
                count = count.checked_add(1)?;
                let [t0, t1, ..] = temperature.to_le_bytes();
                let [h0, h1, ..] = humidity.to_le_bytes();
                let [c1, c0] = held.first_chunk::<2>().map_or([0; 2], |held| *held);
                let measurement = u32::from_be_bytes([t1, t0, h1, h0]);
                let challenge = u32::from(c1) << 16 | u32::from(c0);
                let said = [count, measurement, start, challenge];
                Some(registers(said, send(keeper, said)?))
            });
            if let Some(answer) = answer {
                dertos_qemu_uart::write(answer.bytes());
            }
        }
        check(send(measurer, QUIT).is_none() && send(keeper, QUIT).is_none());
        stop()
    }

    /// The input registers: the temperature and the humidity in
    /// hundredths, the number of the start and that of the measurement in
    /// two registers each, and the 16 bytes of the tag, two in each
    /// register. A register is sent with its higher byte first.
    fn registers(said: Message, tag: Message) -> [u16; 14] {
        let [count, measurement, start, _] = said;
        let [m3, m2, m1, m0] = measurement.to_le_bytes();
        let [s0, s1, s2, s3] = start.to_le_bytes();
        let [c0, c1, c2, c3] = count.to_le_bytes();
        let mut bytes = [0; 28];
        let (head, tagged) = bytes.split_at_mut(12);
        head.copy_from_slice(&[m0, m1, m2, m3, s3, s2, s1, s0, c3, c2, c1, c0]);
        for (place, word) in tagged.as_chunks_mut::<4>().0.iter_mut().zip(tag) {
            *place = word.to_le_bytes();
        }
        let mut registers = [0; 14];
        for (register, pair) in registers.iter_mut().zip(bytes.as_chunks::<2>().0) {
            *register = u16::from_be_bytes(*pair);
        }
        registers
    }

    /// A measurement of the sensor: 1, the temperature and the humidity,
    /// in hundredths; or nothing, when the sensor gave none.
    #[must_use]
    pub fn measured() -> Message {
        let mut answer = [0; 6];
        if write(dertos_qemu_sht45::ADDRESS, &[dertos_qemu_sht45::MEASURE]).is_ok() {
            for _ in 0..TRIES {
                if read(dertos_qemu_sht45::ADDRESS, &mut answer).is_ok() {
                    let Some(reading) = dertos_qemu_sht45::reading(answer) else {
                        break;
                    };
                    let temperature = u32::from_le_bytes(reading.temperature.to_le_bytes());
                    return [1, temperature, reading.humidity, 0];
                }
            }
        }
        [0; 4]
    }
}

/// The tasks of the reference application, the scenario `node`, as its
/// system numbers them, and what they tell each other (ADR 0049).
#[cfg(feature = "device")]
pub mod node {
    include!(concat!(env!("OUT_DIR"), "/node.rs"));

    /// The sign of life of `measurer`, for `feeder`.
    pub const MEASURED: u32 = 0b1;

    /// How often `measurer` measures, and `feeder` looks at the clocks and
    /// for a sign of life, in milliseconds.
    pub const PERIOD: u16 = 500;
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
