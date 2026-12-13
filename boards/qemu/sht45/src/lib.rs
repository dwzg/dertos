//! What a task makes of the bytes of a Sensirion SHT45, a sensor of
//! temperature and relative humidity on an I2C bus (ADR 0035).
//!
//! The sensor is told what to do with one byte, and answers in words of
//! two bytes, each followed by a checksum: CRC-8 with the polynomial 0x31,
//! starting from 0xFF. A word whose checksum is wrong is no word. Its
//! readings are turned into hundredths of a degree Celsius and of a
//! percent by the formulas of its data sheet, in whole numbers. A
//! temperature outside the range in which the sensor works is no reading:
//! it does not come from a sensor that works. A humidity a little outside
//! 0 to 100 % is what the data sheet says to cut off, and is.
//!
//! Nothing here reaches the bus, which is the task's (`boards/qemu/i2c`):
//! this is arithmetic on bytes, tested on the development machine.

#![no_std]
#![forbid(unsafe_code)]

/// The address of the sensor on the bus, as the board with it is made.
pub const ADDRESS: u8 = 0x44;

/// Read the serial number: two words.
pub const SERIAL: u8 = 0x89;

/// Measure temperature and humidity, as exactly as the sensor can: two
/// words.
pub const MEASURE: u8 = 0xFD;

/// How long such a measurement takes at most, in milliseconds: 8.3 in the
/// data sheet. Asked before, the sensor does not answer.
pub const MEASURING_MS: u64 = 9;

/// The range in which the sensor works, in hundredths of a degree.
const COLDEST: i32 = -4_000;
const HOTTEST: i32 = 12_500;

/// The checksum of a word.
pub fn checksum(word: [u8; 2]) -> u8 {
    let mut crc = 0xFF_u8;
    for byte in word {
        crc ^= byte;
        for _ in 0..8 {
            let carry = crc & 0x80 != 0;
            crc <<= 1;
            if carry {
                crc ^= 0x31;
            }
        }
    }
    crc
}

/// The word in three bytes, if its checksum is right.
fn word(bytes: [u8; 3]) -> Option<u16> {
    let [high, low, crc] = bytes;
    (checksum([high, low]) == crc).then_some(u16::from_be_bytes([high, low]))
}

/// The two words of an answer, if both checksums are right.
fn words(answer: [u8; 6]) -> Option<(u16, u16)> {
    let [a, b, c, d, e, f] = answer;
    Some((word([a, b, c])?, word([d, e, f])?))
}

/// The serial number in an answer to `SERIAL`.
// IMPLEMENTS: REQ-SNS-001
pub fn serial(answer: [u8; 6]) -> Option<u32> {
    let [a, b, _, d, e, _] = answer;
    words(answer)?;
    Some(u32::from_be_bytes([a, b, d, e]))
}

/// A measurement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Reading {
    /// The temperature, in hundredths of a degree Celsius.
    pub temperature: i32,
    /// The relative humidity, in hundredths of a percent.
    pub humidity: u32,
}

/// `scale * word / 65535`, rounded down: the formulas of the data sheet,
/// whose largest product fits a `u32`.
fn scaled(scale: u32, word: u16) -> u32 {
    scale.saturating_mul(u32::from(word)) / 0xFFFF
}

/// The measurement in an answer to `MEASURE`, if both checksums are right
/// and the temperature is one at which the sensor works.
// IMPLEMENTS: REQ-SNS-001
pub fn reading(answer: [u8; 6]) -> Option<Reading> {
    let (temperature, humidity) = words(answer)?;
    // -45 + 175 * t / 65535 degrees; the scaled part is at most 17500.
    let temperature = i32::try_from(scaled(17_500, temperature)).ok()?;
    let temperature = temperature.wrapping_sub(4_500);
    // -6 + 125 * h / 65535 percent, cut to 0 to 100.
    let humidity = scaled(12_500, humidity).saturating_sub(600).min(10_000);
    (COLDEST..=HOTTEST)
        .contains(&temperature)
        .then_some(Reading {
            temperature,
            humidity,
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// An answer whose two words are `first` and `second`, with their
    /// checksums.
    fn answer(first: u16, second: u16) -> [u8; 6] {
        let [a, b] = first.to_be_bytes();
        let [d, e] = second.to_be_bytes();
        [a, b, checksum([a, b]), d, e, checksum([d, e])]
    }

    // TESTS: REQ-SNS-001
    #[test]
    fn the_checksum_is_that_of_the_data_sheet() {
        assert_eq!(checksum([0xBE, 0xEF]), 0x92);
        assert_eq!(checksum([0x00, 0x00]), 0x81);
    }

    // TESTS: REQ-SNS-001
    #[test]
    fn the_serial_number_of_the_sensor_on_the_desk_is_read() {
        let answer = [0x0D, 0x53, 0xEC, 0xFE, 0xEC, 0x48];
        assert_eq!(serial(answer), Some(0x0D53_FEEC));
    }

    // TESTS: REQ-SNS-001
    #[test]
    fn a_wrong_checksum_in_either_word_is_no_answer() {
        for at in 0..6 {
            for bit in 0..8 {
                let mut changed = answer(0x6666, 0x8000);
                changed[at] ^= 1 << bit;
                assert_eq!(serial(changed), None);
                assert_eq!(reading(changed), None);
            }
        }
    }

    // TESTS: REQ-SNS-001
    #[test]
    fn readings_follow_the_formulas_of_the_data_sheet() {
        // 175 * 0x6666 / 65535 = 70 degrees, less 45; 125 * 0x8000 / 65535
        // is 62.50095, less 6.
        let reading = reading(answer(0x6666, 0x8000));
        assert_eq!(
            reading,
            Some(Reading {
                temperature: 2_500,
                humidity: 5_650,
            })
        );
    }

    // TESTS: REQ-SNS-001
    #[test]
    fn the_humidity_is_cut_to_what_can_be() {
        let dry = reading(answer(0x6666, 0)).map(|r| r.humidity);
        let wet = reading(answer(0x6666, 0xFFFF)).map(|r| r.humidity);
        let last_dry = reading(answer(0x6666, 3150)).map(|r| r.humidity);
        let first_damp = reading(answer(0x6666, 3151)).map(|r| r.humidity);
        assert_eq!((dry, last_dry, first_damp), (Some(0), Some(0), Some(1)));
        let last_damp = reading(answer(0x6666, 55573)).map(|r| r.humidity);
        let first_wet = reading(answer(0x6666, 55574)).map(|r| r.humidity);
        assert_eq!(
            (last_damp, first_wet, wet),
            (Some(9_999), Some(10_000), Some(10_000))
        );
    }

    // TESTS: REQ-SNS-001
    #[test]
    fn a_temperature_at_which_the_sensor_does_not_work_is_no_reading() {
        let at = |word| reading(answer(word, 0x8000)).map(|r| r.temperature);
        // Rounded down, word 1873 is the first at -40 degrees and 63666
        // the last at 125.
        assert_eq!(at(0), None);
        assert_eq!(at(1872), None);
        assert_eq!(at(1873), Some(-4_000));
        assert_eq!(at(1874), Some(-4_000));
        assert_eq!(at(0x6666), Some(2_500));
        assert_eq!(at(63_666), Some(12_500));
        assert_eq!(at(63_667), None);
        assert_eq!(at(0xFFFF), None);
    }
}
