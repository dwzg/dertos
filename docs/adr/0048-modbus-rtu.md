# ADR 0048: Modbus RTU, with answers that carry a tag

Date: 2026-12-15; decision 3 changed the same day, when the first stage began to number starts, and decisions 1, 3 and 4 again when the master's challenge came (decision 6). Status: accepted and built, on the NUCLEO-U575ZI-Q.

## TL;DR

The first industrial protocol is Modbus RTU, as a slave on a serial line. The library `dertos-modbus` checks a frame and answers the two functions a sensor needs: reading input registers (4), and writing a holding register (6), which here holds the master's challenge. Everything else gets an exception. On the device a task that has the UART answers with the temperature and humidity of the sensor, the number of the device's start, the number of the measurement since, and a tag of those and of the challenge from the task that keeps the key (ADR 0047). A master can then tell a value of this device from one that something on the line made up, and an answer made after it chose its challenge from one recorded earlier. The scenario `modbus` has `cargo xtask board` be the master on the serial port of the debug probe: twelve frames. Twice it writes a random challenge and reads; the answers are measurements whose check and tag the master computes itself. Three frames get exceptions, two get no answer. The library is tested, not proven.

## ELI5

A sensor sits on a long cable with other devices. A computer at the other end calls out "device 17, what is your temperature?", and only device 17 answers. Each call and answer ends with a short check number, so a crackle on the cable is noticed. Our device also signs each answer with a secret that only it and the computer know. Before it asks, the computer tells the device a random number, and the signature covers that number too. Then nobody else on the cable can pretend to be it, and an answer recorded earlier cannot be passed off as a new one: it would have to know the number before the computer chose it.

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
   address, holding, registers)`: nothing to a frame with a wrong CRC-16 or for
   another address (also not to 0, which is for writing); for function 4 the
   registers asked for, most significant byte first; exception 1 for any
   other function, 3 for a count of registers of 0 or more than 125 or a
   request of another length, 2 for registers that the slave does not have,
   4 when it cannot read them now; for function 6 the holding register
   named gets the value given, and the answer repeats the request, or
   exception 2 for a register that the slave does not have. `registers`
   gets what the holding registers hold, and is called only for a request
   that is answered with input registers, so the slave measures only
   then.
2. **A frame ends at silence**, as the standard says: 1.75 ms above
   19 200 bit/s. The UART counts it (404 bits at 230 400 bit/s), keeps up to
   eight bytes meanwhile, and raises its interrupt when a frame has ended:
   one kernel entry for a frame, not one for a byte. A request to read
   input registers has eight bytes. A longer frame is lost in the UART and
   not answered; this slave answers no function that needs one.
   `dertos-qemu-uart` gains `listen`, `heard` and `write` for the device
   (in its unsafe-code exception); `write` sends an answer without a pause,
   as a frame must be.
3. **The input registers of the slave in the scenario** are fourteen: the
   temperature and the humidity in hundredths (as the SHT45 library gives
   them), the number of the start in two registers and the number of the
   measurement since in two, high first, and the 16 bytes of the tag in
   eight. The tag is the keeper's (ADR 0047) for the four words count,
   temperature and humidity (two halves of one word), start, and the
   challenge (decision 6), sent by the slave: HMAC-SHA-256 with the
   device's key of the slave's task number and the four words, cut to 16
   bytes. The number of the start is the first stage's (REQ-BOOT-010, ADR
   0037): it writes a pair of records at every start and leaves the pair's
   number in a backup register, the device `start`, which the slave is
   given. A task can write that register too, and mislead itself alone;
   the slave is not given the words of updates (`words`), which it does not
   need. A start without a number (zero: the flash took no pair) answers
   exception 4, as without a measurement. The keeper is unchanged: it tags
   what a task says, and the slave says the numbers.
   Before, there were twelve registers and the fourth word was 0, and an
   answer recorded in an earlier run could be played back. Then, until the
   challenge, an answer of this start could be held back and given
   later. Each request for registers is a new measurement
   (the task that has the sensor polls it until it answers, about 9 ms).
4. **The scenario `modbus`**, on the device only: `slave` (UART), `measurer`
   (I2C bus), `keeper` (key). `cargo xtask board` is the master
   (`xtask/src/modbus.rs`): once the device has started it sends twelve
   frames, waits for each answer or for silence, and checks what came: a
   write of the challenge is repeated; an answer to a read has the right
   check, address and length, a temperature and humidity that the sensor
   can give, the number 1 and then 2, and the tag that the master makes
   with the public test key over the challenge it wrote; an exception has
   the right code, also for a write to a register that the slave does not
   have; a wrong check, another address and a frame too long get no
   answer. Its CRC, the order of the registers and the tag are written
   there a second time, apart from the code on the device. The master ends
   the run at the first thing that is wrong.
5. **Only the order of the kernel entries is compared** in that scenario,
   not their times: when the master sends depends on the computer and its
   USB. The order is fixed, since the master waits for each answer.

6. **A challenge from the master.** The slave has two holding registers,
   which together hold a number of 32 bits, zero at every start. A master
   that wants a recent answer writes a number that nobody can guess into
   them, the high half first, each with function 6 in a frame of eight
   bytes, which the UART keeps whole. The tag of the next answers covers
   that number, so an answer that the master accepts was made after it
   chose the number. Anyone on the line can write the registers too: that
   makes the master's check fail, which it could also do by talking over
   the line, and changes nothing else on the device. A longer frame that
   writes both registers at once (function 16, thirteen bytes) does not
   fit the UART without DMA.

## Evidence

- Host tests of the library: the example of the standard (slave 17,
  register 8) byte for byte; every single changed bit of a request and
  every shortened request is ignored; every exception; registers read only
  for a request answered with them; the longest answer. Mutation testing
  (`cargo xtask deep`) includes the library.
- `cargo xtask board modbus`: as expected four times in a row
  (2026-12-15), the sensor at about 21.7 °C and 59 %. With the number of
  the start: as expected, start 258 after the pages were written with
  0xFF (ADR 0037, decision 2), and the master checks that both answers
  carry the same number, not zero, under the tag. Three resets of the
  chip afterwards left the numbers 260, 261, 262 in the backup register.
- Host tests of the first stage's pages: every start's number is greater
  than all before, also when the power fails in any write or erase, in six
  ways, and again in the next start (REQ-BOOT-010).
- Controls, each of which failed as it must: another key in the device's
  page (frame 1: "the tag is wrong"); the slave's check of the CRC taken
  out (frame 2 answered); with the challenge, a slave that leaves it out
  of the tag (frame 3: "the tag is wrong").
- With the challenge: `cargo xtask board modbus` and `node` as expected
  (2026-12-15); host tests of function 6 (written, repeated, not written
  by a frame that is not answered, exception 2), and of the master's
  reading, where a changed challenge, count or slave is refused.

## Consequences

- A master that wants authenticity writes a new challenge, reads all
  fourteen registers, checks the tag over its challenge, and takes an
  answer only if its start and measurement, as a pair, are greater than
  the last it took (SM-T14). An answer cannot then be withheld and given
  later, or given twice. A master that reads without writing a new
  challenge gets answers as before: new, but perhaps held back.
- Every start costs the flash two writes and every 256th start an erase of
  a page: five million starts (ADR 0037, decision 2).
- Anyone on the line can read the values and ask for them; a flood of
  frames keeps only the slave busy, the least urgent task of the system.
- One function writes, and only the challenge: nothing on the line
  changes what the device does.
- The library is not in the proven core. A slave answers what it parsed,
  and the cost of a fault is a wrong answer to one frame; the proven core
  is kept to what decides for the whole system.
- The emulators do not run the scenario: their UARTs are not connected to
  a master.
