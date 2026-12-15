//! Task `slave` of the scenario `modbus`: the task that has the UART, and
//! answers the master on the line.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_modbus::{LONGEST, answer};
use dertos_qemu_tasks::modbus::{ADDRESS, FRAMES, HEARD, KEEPER, MEASURE, MEASURER, SILENCE};
use dertos_qemu_tasks::{QUIT, check};
use dertos_qemu_uart::{LINE, heard, listen, write};
use dertos_user::{Message, Received, enable, receive, send, stop};

dertos_user::task!(main);

// TESTS: REQ-MOD-002
/// Listens on the line, and answers each frame that asks it for its input
/// registers: a measurement of the sensor, how many measurements it has
/// answered with, and the tag of the three that the keeper of the key
/// makes. After `FRAMES` frames it tells the others to stop.
fn main() -> ! {
    listen(SILENCE);
    let mut frame = [0; LONGEST];
    let mut count = 0_u32;
    for _ in 0..FRAMES {
        check(matches!(receive(), Received::Notifications(HEARD)));
        let length = heard(&mut frame);
        enable(LINE);
        let request = length.and_then(|length| frame.get(..length));
        let answer = answer(request.unwrap_or(&[]), ADDRESS, || {
            let [1, temperature, humidity, _] = send(MEASURER, MEASURE)? else {
                return None;
            };
            count = count.wrapping_add(1);
            let said = [count, temperature, humidity, 0];
            Some(registers(said, send(KEEPER, said)?))
        });
        if let Some(answer) = answer {
            write(answer.bytes());
        }
    }
    check(send(MEASURER, QUIT).is_none() && send(KEEPER, QUIT).is_none());
    stop()
}

/// The input registers: the temperature and the humidity in hundredths, the
/// number of the measurement in two registers, and the 16 bytes of the tag
/// of the three, two in each register. A register is sent with its higher
/// byte first.
fn registers(said: Message, tag: Message) -> [u16; 12] {
    let [count, temperature, humidity, _] = said;
    let [t0, t1, ..] = temperature.to_le_bytes();
    let [h0, h1, ..] = humidity.to_le_bytes();
    let [c0, c1, c2, c3] = count.to_le_bytes();
    let mut bytes = [0; 24];
    let (head, tagged) = bytes.split_at_mut(8);
    head.copy_from_slice(&[t1, t0, h1, h0, c3, c2, c1, c0]);
    for (place, word) in tagged.as_chunks_mut::<4>().0.iter_mut().zip(tag) {
        *place = word.to_le_bytes();
    }
    let mut registers = [0; 12];
    for (register, pair) in registers.iter_mut().zip(bytes.as_chunks::<2>().0) {
        *register = u16::from_be_bytes(*pair);
    }
    registers
}
