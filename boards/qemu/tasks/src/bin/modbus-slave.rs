//! Task `slave` of the scenario `modbus`: the task that has the UART, and
//! answers the master on the line.

#![no_std]
#![no_main]
#![forbid(unsafe_code)]

use dertos_modbus::{LONGEST, answer};
use dertos_qemu_tasks::modbus::{ADDRESS, FRAMES, HEARD, KEEPER, MEASURE, MEASURER, SILENCE};
use dertos_qemu_tasks::{QUIT, check};
use dertos_qemu_uart::{LINE, heard, listen, write};
use dertos_qemu_update::this_start;
use dertos_user::{Message, Received, enable, receive, send, stop};

dertos_user::task!(main);

// TESTS: REQ-MOD-002
// TESTS: REQ-BOOT-010
/// Listens on the line, and answers each frame that asks it for its input
/// registers: a measurement of the sensor, the number of this start of
/// the device, how many measurements it has answered with since, and the
/// tag of the four that the keeper of the key makes. The two numbers tell
/// the answer from every earlier one of the device. A start without a
/// number has no measurements to give. After `FRAMES` frames it tells the
/// others to stop.
fn main() -> ! {
    let start = this_start();
    listen(SILENCE);
    let mut frame = [0; LONGEST];
    let mut count = 0_u32;
    for _ in 0..FRAMES {
        check(matches!(receive(), Received::Notifications(HEARD)));
        let length = heard(&mut frame);
        enable(LINE);
        let request = length.and_then(|length| frame.get(..length));
        let answer = answer(request.unwrap_or(&[]), ADDRESS, || {
            if start == 0 {
                return None;
            }
            let [1, temperature, humidity, _] = send(MEASURER, MEASURE)? else {
                return None;
            };
            count = count.checked_add(1)?;
            let said = [count, temperature, humidity, start];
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
/// number of the start and that of the measurement in two registers each,
/// and the 16 bytes of the tag of the four, two in each register. A
/// register is sent with its higher byte first.
fn registers(said: Message, tag: Message) -> [u16; 14] {
    let [count, temperature, humidity, start] = said;
    let [t0, t1, ..] = temperature.to_le_bytes();
    let [h0, h1, ..] = humidity.to_le_bytes();
    let [s0, s1, s2, s3] = start.to_le_bytes();
    let [c0, c1, c2, c3] = count.to_le_bytes();
    let mut bytes = [0; 28];
    let (head, tagged) = bytes.split_at_mut(12);
    head.copy_from_slice(&[t1, t0, h1, h0, s3, s2, s1, s0, c3, c2, c1, c0]);
    for (place, word) in tagged.as_chunks_mut::<4>().0.iter_mut().zip(tag) {
        *place = word.to_le_bytes();
    }
    let mut registers = [0; 14];
    for (register, pair) in registers.iter_mut().zip(bytes.as_chunks::<2>().0) {
        *register = u16::from_be_bytes(*pair);
    }
    registers
}
