//! The master of Modbus RTU in the scenario `modbus` of the device (ADR
//! 0048), and in the reference application, the scenario `node` (ADR 0049).
//!
//! The slave on the device has the UART that the debug probe passes on to
//! the serial port of the computer. While the scenario runs, the master
//! writes twelve frames to that port and reads what comes back from the
//! file into which the device's UART is copied. Twice it writes a new
//! challenge of 32 bits, chosen at random, into the slave's two holding
//! registers, which the slave must repeat, and then asks for every input
//! register, which must be answered with a measurement, the number of the
//! device's start, which may be none but zero, and the tag of those and
//! the challenge. Three frames must be answered with an exception, two
//! must not be answered. What the master checks is written here a second
//! time, apart from the code on the device: the check of a frame, the
//! order of the registers, and the tag, which it makes with the key that
//! `cargo xtask` gives the device.

use std::fs::{self, OpenOptions};
use std::io::{Read, Write};
use std::path::Path;
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use crate::{Result, layout, root};

/// The scenarios with a slave on the line.
pub const SCENARIOS: &[&str] = &["modbus", "node"];

/// The address of the slave.
const ADDRESS: u8 = 17;

/// How many input registers the slave has, the function that reads them,
/// and the function that writes a holding register.
const REGISTERS: u8 = 14;
const READ: u8 = 4;
const WRITE: u8 = 6;

/// How long the master waits for the device to start after it has marked
/// the start of what its UART sends, for an answer, and for the line to be
/// quiet after a frame that is not answered or between two frames.
const STARTING: Duration = Duration::from_millis(1500);
const ANSWERING: Duration = Duration::from_secs(2);
const QUIET: Duration = Duration::from_millis(400);

/// How long the device may take from the start of the run to marking that
/// its UART sends: the probe writes its flash first.
const FLASHING: Duration = Duration::from_secs(120);

/// What the UART of the device sends first at each start.
const MARK: &[u8] = b"uart\n";

/// The master while it works.
pub struct Master(JoinHandle<std::result::Result<String, String>>);

impl Master {
    /// Begins to be the master of the slave that is task `slave` of the
    /// system of `scenario`, on serial port `port`, reading the device's
    /// UART from `heard`.
    pub fn start(scenario: &str, port: &str, heard: &Path) -> Result<Self> {
        let slave = slave(scenario)?;
        let port = OpenOptions::new().write(true).open(port)?;
        let heard = heard.to_path_buf();
        Ok(Self(thread::spawn(move || ask(port, &heard, slave))))
    }

    /// Whether the master has done all it does.
    pub fn ended(&self) -> bool {
        self.0.is_finished()
    }

    /// What the slave measured, as the master says it, once the master has
    /// ended; or what was wrong.
    pub fn finish(self) -> std::result::Result<String, String> {
        self.0
            .join()
            .unwrap_or_else(|_| Err("the master failed".to_owned()))
    }
}

/// The number of the task `slave` in the system of `scenario`.
fn slave(scenario: &str) -> Result<usize> {
    let description = root().join("boards/qemu/systems").join(scenario);
    let description = fs::read_to_string(description.with_extension("toml"))?;
    let names = dertos_config::names(&description)?;
    let slave = names.iter().position(|name| name == "slave");
    Ok(slave.ok_or("the scenario has a task `slave`")?)
}

/// What the master sends, with `challenges` written before each of its two
/// reads, and what must come back: a frame of that many bytes, or nothing.
fn frames(challenges: [u32; 2]) -> [(Vec<u8>, Option<usize>); 12] {
    let all = [ADDRESS, READ, 0, 0, 0, REGISTERS];
    let mut unchecked = checked(&all);
    if let Some(last) = unchecked.last_mut() {
        *last ^= 1;
    }
    let answer = Some(usize::from(REGISTERS).saturating_mul(2).saturating_add(5));
    let [[a, b, c, d], [e, f, g, h]] = challenges.map(u32::to_be_bytes);
    [
        (checked(&[ADDRESS, WRITE, 0, 0, a, b]), Some(8)),
        (checked(&[ADDRESS, WRITE, 0, 1, c, d]), Some(8)),
        (checked(&all), answer),
        (unchecked, None),
        (checked(&[ADDRESS + 1, READ, 0, 0, 0, REGISTERS]), None),
        (checked(&[ADDRESS, 3, 0, 0, 0, 1]), Some(5)),
        (checked(&[ADDRESS, READ, 0, REGISTERS - 2, 0, 4]), Some(5)),
        (checked(&[ADDRESS, WRITE, 0, 2, 0, 1]), Some(5)),
        // Writing two registers: longer than the eight bytes that the
        // slave can hear whole.
        (checked(&[ADDRESS, 16, 0, 0, 0, 2, 4, 0, 1, 0, 2]), None),
        (checked(&[ADDRESS, WRITE, 0, 0, e, f]), Some(8)),
        (checked(&[ADDRESS, WRITE, 0, 1, g, h]), Some(8)),
        (checked(&all), answer),
    ]
}

/// Two challenges that nobody can guess, from the operating system.
fn challenges() -> std::result::Result<[u32; 2], String> {
    let mut bytes = [0; 8];
    fs::File::open("/dev/urandom")
        .and_then(|mut random| random.read_exact(&mut bytes))
        .map_err(|error| error.to_string())?;
    let (first, second) = bytes.split_at(4);
    let word = |bytes: &[u8]| u32::from_le_bytes(bytes.try_into().unwrap_or_default());
    Ok([word(first), word(second)])
}

/// Sends the frames once the device has started, and checks what comes
/// back.
// TESTS: REQ-MOD-001
// TESTS: REQ-MOD-002
// TESTS: REQ-APP-001
fn ask(mut port: std::fs::File, heard: &Path, slave: usize) -> std::result::Result<String, String> {
    let started = Instant::now();
    let begun = loop {
        let all = fs::read(heard).map_err(|error| error.to_string())?;
        if let Some(at) = all.windows(MARK.len()).position(|bytes| bytes == MARK) {
            break at.saturating_add(MARK.len());
        }
        if started.elapsed() > FLASHING {
            return Err("the device did not start".to_owned());
        }
        thread::sleep(Duration::from_millis(20));
    };
    thread::sleep(STARTING);
    let mut said = Vec::new();
    let mut count = 0_u32;
    let mut start = None;
    let challenges = challenges()?;
    let mut challenged = challenges.into_iter();
    for (number, (frame, answer)) in (1..).zip(frames(challenges)) {
        let before = length(heard)?;
        port.write_all(&frame).map_err(|error| error.to_string())?;
        let came = match answer {
            Some(bytes) => waited(heard, before.saturating_add(bytes))?,
            None => {
                thread::sleep(QUIET);
                length(heard)?
            }
        };
        thread::sleep(QUIET);
        let all = fs::read(heard).map_err(|error| error.to_string())?;
        let back = all.get(before.max(begun)..).unwrap_or(&[]);
        if back.len() != came.saturating_sub(before)
            || answer != (!back.is_empty()).then_some(back.len())
        {
            return Err(format!("frame {number}: answered with {back:02x?}"));
        }
        match frame.get(1) {
            _ if back.is_empty() => {}
            Some(&READ) if back.len() > 5 => {
                count = count.saturating_add(1);
                let challenge = challenged.next().unwrap_or_default();
                let (this, what) = measured(back, slave, count, challenge)
                    .map_err(|why| format!("frame {number}: {why}"))?;
                if this == 0 || start.is_some_and(|start| start != this) {
                    return Err(format!("frame {number}: start {this}"));
                }
                start = Some(this);
                said.push(what);
            }
            Some(&WRITE) if back.len() > 5 => {
                if back != frame {
                    return Err(format!("frame {number}: answered with {back:02x?}"));
                }
            }
            Some(&function) => {
                let refused = [
                    ADDRESS,
                    function | 0x80,
                    if function == READ || function == WRITE {
                        2
                    } else {
                        1
                    },
                ];
                if back != checked(&refused) {
                    return Err(format!("frame {number}: answered with {back:02x?}"));
                }
            }
            None => {}
        }
    }
    let start = start.unwrap_or(0);
    Ok(format!("{} in start {start}", said.join(", then ")))
}

/// How many bytes the device's UART has sent.
fn length(heard: &Path) -> std::result::Result<usize, String> {
    fs::metadata(heard)
        .map(|file| usize::try_from(file.len()).unwrap_or(usize::MAX))
        .map_err(|error| error.to_string())
}

/// Waits until the device's UART has sent `bytes` bytes, or the time for an
/// answer is over; how many it has sent.
fn waited(heard: &Path, bytes: usize) -> std::result::Result<usize, String> {
    let asked = Instant::now();
    loop {
        let length = length(heard)?;
        if length >= bytes || asked.elapsed() > ANSWERING {
            return Ok(length);
        }
        thread::sleep(Duration::from_millis(10));
    }
}

/// What an answer with every register says, if it is one: a temperature
/// and a humidity that the sensor can measure, the number of the start, the
/// `count`th measurement, and the tag that the keeper makes for task
/// `slave` of those and of `challenge`. Returns the number of the start,
/// and the measurement.
fn measured(
    answer: &[u8],
    slave: usize,
    count: u32,
    challenge: u32,
) -> std::result::Result<(u32, String), String> {
    let length = answer.len().saturating_sub(2);
    let (frame, check) = answer.split_at(length);
    if crc(frame).to_le_bytes() != check {
        return Err("the check is wrong".to_owned());
    }
    let Some(([ADDRESS, READ, 28], registers)) =
        frame.split_first_chunk::<3>().map(|(a, b)| (*a, b))
    else {
        return Err(format!("the frame begins with {:02x?}", frame.get(..3)));
    };
    let word = |at: usize| {
        registers
            .get(at..at.saturating_add(2))
            .map_or(0, |pair| u16::from_be_bytes([pair[0], pair[1]]))
    };
    let temperature = i32::from(i16::from_be_bytes(word(0).to_be_bytes()));
    let humidity = u32::from(word(2));
    let start = u32::from(word(4)) << 16 | u32::from(word(6));
    let counted = u32::from(word(8)) << 16 | u32::from(word(10));
    let tag = registers.get(12..).unwrap_or(&[]);
    if !(-4500..=13000).contains(&temperature) || humidity > 10_000 {
        return Err(format!("{temperature} and {humidity} cannot be measured"));
    }
    if counted != count {
        return Err(format!("measurement {counted}, not {count}"));
    }
    let slave = u32::try_from(slave).map_err(|error| error.to_string())?;
    let said = [
        slave,
        count,
        u32::from(word(0)) << 16 | u32::from(word(2)),
        start,
        challenge,
    ];
    let bytes: Vec<u8> = said.iter().flat_map(|word| word.to_le_bytes()).collect();
    let made = dertos_core::hmac::hmac(&layout::TEST_KEY, &bytes);
    if made.get(..16) != Some(tag) {
        return Err("the tag is wrong".to_owned());
    }
    let sign = if temperature < 0 { "-" } else { "" };
    let degrees = temperature.unsigned_abs();
    let (whole, hundredths) = (degrees / 100, degrees % 100);
    let (wet, wet_hundredths) = (humidity / 100, humidity % 100);
    Ok((
        start,
        format!("{sign}{whole}.{hundredths:02} °C and {wet}.{wet_hundredths:02} %"),
    ))
}

/// `said` and its check.
fn checked(said: &[u8]) -> Vec<u8> {
    let mut frame = said.to_vec();
    frame.extend(crc(said).to_le_bytes());
    frame
}

/// CRC-16 of Modbus: the polynomial x^16 + x^15 + x^2 + 1, bits taken
/// least significant first, from all ones.
fn crc(bytes: &[u8]) -> u16 {
    bytes.iter().fold(0xFFFF, |crc: u16, byte| {
        (0..8).fold(crc ^ u16::from(*byte), |crc, _| {
            (crc >> 1) ^ if crc & 1 == 1 { 0xA001 } else { 0 }
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_check_is_that_of_modbus() {
        assert_eq!(crc(b"123456789"), 0x4B37);
        assert_eq!(
            checked(&[0x11, 0x04, 0x00, 0x08, 0x00, 0x01])[6..],
            [0xB2, 0x98]
        );
    }

    #[test]
    fn an_answer_is_read_as_the_slave_writes_it() {
        let (temperature, humidity, start, count, slave, challenge) =
            (-1234_i16, 4567_u16, 70_000_u32, 3_u32, 2_usize, 0x8765_4321);
        let measurement = u32::from_be_bytes([
            temperature.to_be_bytes()[0],
            temperature.to_be_bytes()[1],
            humidity.to_be_bytes()[0],
            humidity.to_be_bytes()[1],
        ]);
        let said = [2, 3, measurement, start, challenge];
        let bytes: Vec<u8> = said.iter().flat_map(|word| word.to_le_bytes()).collect();
        let tag = dertos_core::hmac::hmac(&layout::TEST_KEY, &bytes);
        let mut frame = vec![ADDRESS, READ, 28];
        frame.extend(temperature.to_be_bytes());
        frame.extend(humidity.to_be_bytes());
        frame.extend(start.to_be_bytes());
        frame.extend(count.to_be_bytes());
        frame.extend(&tag[..16]);
        let answer = checked(&frame);
        assert_eq!(
            measured(&answer, slave, count, challenge),
            Ok((start, "-12.34 °C and 45.67 %".to_owned()))
        );
        assert!(measured(&answer, slave + 1, count, challenge).is_err());
        assert!(measured(&answer, slave, count + 1, challenge).is_err());
        assert!(measured(&answer, slave, count, challenge ^ 1).is_err());
        for byte in [3, 5, 7, 12] {
            let mut changed = answer.clone();
            changed[byte] ^= 1;
            let changed = checked(&changed[..changed.len() - 2]);
            assert!(
                measured(&changed, slave, count, challenge).is_err(),
                "{byte}"
            );
        }
    }
}
