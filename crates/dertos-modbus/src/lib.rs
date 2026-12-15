//! The slave side of Modbus RTU, for a task that answers on a serial line.
//!
//! A master on the line sends a frame: the address of a slave, a function,
//! its data, and a CRC-16 of all that, least significant byte first. The
//! slave with that address answers; a frame with a wrong check is ignored,
//! as is one for another slave (Modbus over serial line, V1.02, 2.4 and
//! 6.2.2). Where one frame ends and the next begins is told by a silence
//! on the line, which is the driver's to see; this library gets a frame
//! whole.
//!
//! Two functions are answered (Modbus application protocol, V1.1b3). One
//! is 4, reading input registers (6.4): numbers of 16 bits that the slave
//! measures, sent most significant byte first. The other is 6, writing a
//! single holding register (6.6): a number of 16 bits that the master
//! leaves with the slave, and that the slave may use in what it measures;
//! the answer repeats the request. Every other function is answered with
//! the exception "illegal function", a count of registers that the
//! standard does not allow with "illegal data value", registers that the
//! slave does not have with "illegal data address", and a request for
//! registers that the slave cannot read now with "slave device failure".

#![no_std]
#![forbid(unsafe_code)]

/// The most bytes that a frame has.
pub const LONGEST: usize = 256;

/// The function that reads input registers.
pub const READ_INPUT_REGISTERS: u8 = 4;

/// The function that writes one holding register.
pub const WRITE_SINGLE_REGISTER: u8 = 6;

/// The most registers that one request may read.
const MOST_REGISTERS: u16 = 125;

/// What the slave answers instead, when it cannot do what it is asked.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Exception {
    /// A function that the slave does not have.
    IllegalFunction = 1,
    /// Registers that the slave does not have.
    IllegalDataAddress = 2,
    /// A request whose data the standard does not allow.
    IllegalDataValue = 3,
    /// Registers that the slave cannot read now.
    DeviceFailure = 4,
}

/// CRC-16 as Modbus RTU computes it: the polynomial 0xA001 in reflected
/// form, starting from all ones.
pub fn crc(bytes: &[u8]) -> u16 {
    let mut crc = 0xFFFF_u16;
    for byte in bytes {
        crc ^= u16::from(*byte);
        for _ in 0..8 {
            let low = crc & 1;
            crc >>= 1;
            if low != 0 {
                crc ^= 0xA001;
            }
        }
    }
    crc
}

/// A frame that the slave sends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Frame {
    bytes: [u8; LONGEST],
    length: usize,
}

impl Frame {
    /// A frame for `address` with `function`: nothing else yet.
    fn new(address: u8, function: u8) -> Self {
        let mut frame = Frame {
            bytes: [0; LONGEST],
            length: 0,
        };
        frame.push(address);
        frame.push(function);
        frame
    }

    /// Adds `byte`. A frame never needs more than it has room for: the
    /// longest answer has 5 bytes and 125 registers.
    fn push(&mut self, byte: u8) {
        if let Some(place) = self.bytes.get_mut(self.length) {
            *place = byte;
            self.length = self.length.saturating_add(1);
        }
    }

    /// Ends the frame with its check.
    fn finished(mut self) -> Self {
        let [low, high] = crc(self.bytes()).to_le_bytes();
        self.push(low);
        self.push(high);
        self
    }

    /// The bytes of the frame, check included.
    pub fn bytes(&self) -> &[u8] {
        self.bytes.get(..self.length).unwrap_or(&[])
    }
}

/// What the slave with `address`, the holding registers `holding` and `N`
/// input registers answers to `request`, a frame received whole: nothing
/// to a frame with a wrong check or for another slave, an exception, the
/// request itself once the holding register it names has the value it
/// gives, or the input registers asked for, of those that `registers`
/// gives for what the holding registers hold. `registers` is called only
/// for a request that is answered with input registers, and gives none
/// when the slave cannot read them now.
// IMPLEMENTS: REQ-MOD-001
pub fn answer<const N: usize>(
    request: &[u8],
    address: u8,
    holding: &mut [u16],
    registers: impl FnOnce(&[u16]) -> Option<[u16; N]>,
) -> Option<Frame> {
    let said = request.get(..request.len().checked_sub(2)?)?;
    let &[low, high] = request.get(said.len()..)? else {
        return None;
    };
    let (&[to, function], data) = said.split_first_chunk::<2>()?;
    if crc(said) != u16::from_le_bytes([low, high]) || to != address {
        return None;
    }
    let refuse = |exception: Exception| {
        let mut frame = Frame::new(address, function | 0x80);
        frame.push(exception as u8);
        Some(frame.finished())
    };
    if function != READ_INPUT_REGISTERS && function != WRITE_SINGLE_REGISTER {
        return refuse(Exception::IllegalFunction);
    }
    let &[first_high, first_low, value_high, value_low] = data else {
        return refuse(Exception::IllegalDataValue);
    };
    let first = usize::from(u16::from_be_bytes([first_high, first_low]));
    let value = u16::from_be_bytes([value_high, value_low]);
    if function == WRITE_SINGLE_REGISTER {
        let Some(register) = holding.get_mut(first) else {
            return refuse(Exception::IllegalDataAddress);
        };
        *register = value;
        let mut frame = Frame::new(address, function);
        for byte in data {
            frame.push(*byte);
        }
        return Some(frame.finished());
    }
    let count = value;
    if count == 0 || count > MOST_REGISTERS {
        return refuse(Exception::IllegalDataValue);
    }
    let asked = first..first.saturating_add(usize::from(count));
    if asked.end > N {
        return refuse(Exception::IllegalDataAddress);
    }
    let Some(registers) = registers(holding) else {
        return refuse(Exception::DeviceFailure);
    };
    let asked = registers.get(asked).unwrap_or(&[]);
    let mut frame = Frame::new(address, function);
    frame.push(u8::try_from(count.saturating_mul(2)).unwrap_or(u8::MAX));
    for register in asked {
        let [high, low] = register.to_be_bytes();
        frame.push(high);
        frame.push(low);
    }
    Some(frame.finished())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `said` with its check.
    fn checked(said: &[u8]) -> [u8; 8] {
        let mut frame = [0; 8];
        frame[..6].copy_from_slice(said);
        frame[6..].copy_from_slice(&crc(said).to_le_bytes());
        frame
    }

    /// Twenty registers of a slave, each a number that says where it is.
    const REGISTERS: [u16; 20] = {
        let mut registers = [0; 20];
        let mut i = 0;
        while i < 20 {
            registers[i] = 0x0100 * i as u16 + 1;
            i += 1;
        }
        registers
    };

    // TESTS: REQ-MOD-001
    #[test]
    fn the_check_is_crc_16_of_modbus() {
        assert_eq!(crc(b"123456789"), 0x4B37);
    }

    // TESTS: REQ-MOD-001
    #[test]
    fn the_example_of_the_standard_is_answered_as_there() {
        // Modbus over serial line, the example of reading input registers:
        // one register from 8 of slave 17, which holds 10.
        let mut registers = [0; 9];
        registers[8] = 10;
        let request = [0x11, 0x04, 0x00, 0x08, 0x00, 0x01, 0xB2, 0x98];
        let answer = answer(&request, 0x11, &mut [], |_| Some(registers)).unwrap();
        assert_eq!(answer.bytes(), [0x11, 0x04, 0x02, 0x00, 0x0A, 0xF8, 0xF4]);
    }

    // TESTS: REQ-MOD-001
    #[test]
    fn registers_are_answered_most_significant_byte_first() {
        let answer = answer(&checked(&[7, 4, 0, 18, 0, 2]), 7, &mut [0; 2], |_| {
            Some(REGISTERS)
        })
        .unwrap();
        let bytes = answer.bytes();
        assert_eq!(bytes[..7], [7, 4, 4, 0x12, 0x01, 0x13, 0x01]);
        assert_eq!(crc(&bytes[..7]).to_le_bytes(), bytes[7..]);
    }

    /// What slave 7 answers to `request`, with `REGISTERS` and two
    /// holding registers.
    fn answered(request: &[u8]) -> Option<Frame> {
        answer(request, 7, &mut [0; 2], |_| Some(REGISTERS))
    }

    // TESTS: REQ-MOD-001
    #[test]
    fn a_frame_with_a_wrong_check_or_for_another_slave_is_not_answered() {
        let mut request = checked(&[7, 4, 0, 0, 0, 1]);
        assert!(answer(&request, 8, &mut [0; 2], |_| Some(REGISTERS)).is_none());
        assert!(answered(&checked(&[0, 4, 0, 0, 0, 1])).is_none());
        for bit in 0..64 {
            request[bit / 8] ^= 1 << (bit % 8);
            assert!(answered(&request).is_none(), "bit {bit}");
            request[bit / 8] ^= 1 << (bit % 8);
        }
        assert!(answered(&request).is_some());
        for length in 0..request.len() {
            assert!(answered(&request[..length]).is_none());
        }
    }

    // TESTS: REQ-MOD-001
    #[test]
    fn registers_are_read_only_for_a_request_answered_with_them() {
        let mut read = 0;
        let mut ask = |request: &[u8]| {
            answer(request, 7, &mut [0; 2], |_| {
                read += 1;
                Some(REGISTERS)
            })
        };
        for request in [
            checked(&[8, 4, 0, 0, 0, 1]),
            checked(&[7, 3, 0, 0, 0, 1]),
            checked(&[7, 4, 0, 0, 0, 0]),
            checked(&[7, 4, 0, 20, 0, 1]),
        ] {
            ask(&request);
        }
        ask(&checked(&[7, 4, 0, 19, 0, 1])).unwrap();
        assert_eq!(read, 1);
    }

    // TESTS: REQ-MOD-001
    #[test]
    fn registers_that_cannot_be_read_now_are_a_failure_of_the_slave() {
        let request = checked(&[7, 4, 0, 0, 0, 1]);
        let answer = answer(&request, 7, &mut [0; 2], |_| None::<[u16; 1]>).unwrap();
        let bytes = answer.bytes();
        assert_eq!(bytes[..3], [7, 0x84, 4]);
        assert_eq!(crc(&bytes[..3]).to_le_bytes(), bytes[3..]);
    }

    /// The exception that `request` is answered with, checked.
    fn exception(request: &[u8]) -> Option<u8> {
        let answer = answered(request)?;
        let bytes = answer.bytes();
        assert_eq!(bytes.len(), 5);
        assert_eq!(crc(&bytes[..3]).to_le_bytes(), bytes[3..]);
        assert_eq!(bytes[..2], [7, request[1] | 0x80]);
        Some(bytes[2])
    }

    // TESTS: REQ-MOD-001
    #[test]
    fn what_the_slave_cannot_do_is_answered_with_an_exception() {
        assert_eq!(exception(&checked(&[7, 3, 0, 0, 0, 1])), Some(1));
        assert_eq!(exception(&checked(&[7, 16, 0, 0, 0, 1])), Some(1));
        assert_eq!(exception(&checked(&[7, 0x81, 0, 0, 0, 1])), Some(1));
        assert_eq!(exception(&checked(&[7, 4, 0, 0, 0, 0])), Some(3));
        assert_eq!(exception(&checked(&[7, 4, 0, 0, 0, 126])), Some(3));
        assert_eq!(exception(&checked(&[7, 4, 0, 19, 0, 2])), Some(2));
        assert_eq!(exception(&checked(&[7, 4, 0xFF, 0xFF, 0, 1])), Some(2));
        assert_eq!(exception(&checked(&[7, 6, 0, 2, 0, 1])), Some(2));
        assert_eq!(exception(&checked(&[7, 6, 0xFF, 0xFF, 0, 1])), Some(2));
        let mut longer = [7, 4, 0, 0, 0, 1, 0, 0, 0];
        let check = crc(&longer[..7]).to_le_bytes();
        longer[7..].copy_from_slice(&check);
        assert_eq!(exception(&longer), Some(3));
    }

    // TESTS: REQ-MOD-001
    #[test]
    fn a_holding_register_is_written_and_the_request_repeated() {
        let mut holding = [0; 2];
        let request = checked(&[7, 6, 0, 1, 0xAB, 0xCD]);
        let echo = answer(&request, 7, &mut holding, |_| Some(REGISTERS)).unwrap();
        assert_eq!(echo.bytes(), request);
        assert_eq!(holding, [0, 0xABCD]);
        // A write that is not answered changes nothing.
        let mut request = checked(&[7, 6, 0, 0, 0x12, 0x34]);
        request[7] ^= 1;
        assert!(answer(&request, 7, &mut holding, |_| Some(REGISTERS)).is_none());
        assert!(
            answer(&checked(&[8, 6, 0, 0, 0x12, 0x34]), 7, &mut holding, |_| {
                Some(REGISTERS)
            })
            .is_none()
        );
        assert_eq!(holding, [0, 0xABCD]);
    }

    // TESTS: REQ-MOD-001
    #[test]
    fn input_registers_are_read_for_what_the_holding_registers_hold() {
        let mut holding = [0x1234, 0x5678];
        let read = answer(&checked(&[7, 4, 0, 0, 0, 1]), 7, &mut holding, |held| {
            Some([held[0] ^ held[1]])
        })
        .unwrap();
        assert_eq!(read.bytes()[3..5], (0x1234_u16 ^ 0x5678).to_be_bytes());
        assert_eq!(holding, [0x1234, 0x5678]);
    }

    // TESTS: REQ-MOD-001
    #[test]
    fn the_most_registers_fit_a_frame() {
        let answer = answer(&checked(&[7, 4, 0, 50, 0, 125]), 7, &mut [], |_| {
            Some([0xABCD; 200])
        })
        .unwrap();
        assert_eq!(answer.bytes().len(), 5 + 2 * 125);
        assert_eq!(answer.bytes()[2], 250);
        assert_eq!(answer.bytes()[3..5], [0xAB, 0xCD]);
    }
}
