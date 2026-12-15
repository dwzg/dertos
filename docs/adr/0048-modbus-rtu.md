# ADR 0048: Modbus RTU, with answers that carry a tag

Date: 2026-12-15. Status: accepted and built, on the NUCLEO-U575ZI-Q.

## TL;DR

The first industrial protocol is Modbus RTU, as a slave on a serial line. The library `dertos-modbus` checks a frame and answers the one function a sensor needs, reading input registers (4), with an exception for everything else. On the device a task that has the UART answers with the temperature and humidity of the sensor, the number of the measurement, and a tag of the three from the task that keeps the key (ADR 0047). A master can then tell a value of this device from one that something on the line made up. The scenario `modbus` has `cargo xtask board` be the master on the serial port of the debug probe: seven frames, two answered with measurements whose check and tag the master computes itself, three with exceptions, two not at all. The library is tested, not proven.

## ELI5

A sensor sits on a long cable with other devices. A computer at the other end calls out "device 17, what is your temperature?", and only device 17 answers. Each call and answer ends with a short check number, so a crackle on the cable is noticed. Our device also signs each answer with a secret that only it and the computer know, and numbers its answers. Then nobody else on the cable can pretend to be it, and an old answer cannot be passed off as a new one within one run.

## Context

- Phase 7 needs one industrial protocol. The user left the choice to me
  (2026-12-15). Modbus RTU is the most common protocol of small field
  devices, is open and free to implement (the specifications are
  published by the Modbus Organization without charge), needs nothing
  but a UART, and a slave is small: a frame, a check and a few functions.
  The alternatives were heavier (CANopen needs a CAN transceiver, which
  the board lacks; HART needs a modem; IO-Link a transceiver; Modbus TCP
  and OPC UA a network stack).
- Modbus has no security of its own. A master cannot tell whether an
  answer came from the device. The key that one task keeps (ADR 0047)
  can make a tag for each answer.
- On the device the UART of the board is the one that the debug probe
  passes on to the USB port (ADR 0032), so the computer on the desk can be
  the master without another wire.
- The UART keeps eight bytes and has a counter for silence on the line
  (receiver timeout). Every kernel entry is printed through the probe,
  which stops the processor for each character: byte by byte the slave
  would miss bytes.

## Decision

1. **The library `dertos-modbus`** (`crates/dertos-modbus`, no unsafe code,
   no dependencies) answers a frame received whole, with `answer(request,
   address, registers)`: nothing to a frame with a wrong CRC-16 or for
   another address (also not to 0, which is for writing); for function 4 the
   registers asked for, most significant byte first; exception 1 for any
   other function, 3 for a count of registers of 0 or more than 125 or a
   request of another length, 2 for registers that the slave does not have,
   4 when it cannot read them now. `registers` is called only for a request
   that is answered with them, so the slave measures only then.
2. **A frame ends at silence**, as the standard says: 1.75 ms above
   19 200 bit/s. The UART counts it (404 bits at 230 400 bit/s), keeps up to
   eight bytes meanwhile, and raises its interrupt when a frame has ended:
   one kernel entry for a frame, not one for a byte. A request to read
   input registers has eight bytes. A longer frame is lost in the UART and
   not answered; this slave answers no function that needs one.
   `dertos-qemu-uart` gains `listen`, `heard` and `write` for the device
   (in its unsafe-code exception); `write` sends an answer without a pause,
   as a frame must be.
3. **The input registers of the slave in the scenario** are twelve: the
   temperature and the humidity in hundredths (as the SHT45 library gives
   them), the number of the measurement in two registers, high first, and
   the 16 bytes of the tag in eight. The tag is the keeper's (ADR 0047) for
   the four words count, temperature, humidity, 0, sent by the slave: HMAC-
   SHA-256 with the device's key of the slave's task number and the four
   words, cut to 16 bytes. Each request for registers is a new measurement
   (the task that has the sensor polls it until it answers, about 9 ms).
4. **The scenario `modbus`**, on the device only: `slave` (UART), `measurer`
   (I2C bus), `keeper` (key). `cargo xtask board` is the master
   (`xtask/src/modbus.rs`): once the device has started it sends seven
   frames, waits for each answer or for silence, and checks what came: an
   answer to a read has the right check, address and length, a temperature
   and humidity that the sensor can give, the number 1 and then 2, and the
   tag that the master makes with the public test key; an exception has
   the right code; a wrong check, another address and a frame too long get
   no answer. Its CRC, the order of the registers and the tag are written
   there a second time, apart from the code on the device. The master ends
   the run at the first thing that is wrong.
5. **Only the order of the kernel entries is compared** in that scenario,
   not their times: when the master sends depends on the computer and its
   USB. The order is fixed, since the master waits for each answer.

## Evidence

- Host tests of the library: the example of the standard (slave 17,
  register 8) byte for byte; every single changed bit of a request and
  every shortened request is ignored; every exception; registers read only
  for a request answered with them; the longest answer. Mutation testing
  (`cargo xtask deep`) includes the library.
- `cargo xtask board modbus`: as expected four times in a row
  (2026-12-15), the sensor at about 21.7 °C and 59 %.
- Controls, each of which failed as it must: another key in the device's
  page (frame 1: "the tag is wrong"); the slave's check of the CRC taken
  out (frame 2 answered).

## Consequences

- A master that wants authenticity reads all twelve registers and checks
  the tag; the tag does not say which request it answers. The number of
  the measurement starts at 1 at every start of the system, so an answer
  recorded in an earlier run can be played back as long as its number is
  higher than the last one the master took. A product keeps the number
  across starts, or adds a challenge from the master (THR-16, SM-T14).
- Anyone on the line can read the values and ask for them; a flood of
  frames keeps only the slave busy, the least urgent task of the system.
- No function writes: nothing on the line changes the device.
- The library is not in the proven core. A slave answers what it parsed,
  and the cost of a fault is a wrong answer to one frame; the proven core
  is kept to what decides for the whole system.
- The emulators do not run the scenario: their UARTs are not connected to
  a master.
