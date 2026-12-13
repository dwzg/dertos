# ADR 0035: A sensor on the I2C bus

Date: 2026-12-13. Status: accepted. Built for the NUCLEO-U575ZI-Q and
tested there with a Sensirion SHT45 on an Adafruit board; the kernel is
unchanged.

## TL;DR

The chip's first I2C bus is a device like the UART, and a task is given it. The board sets up the bus's clock, pins and rate before any task runs; the task only writes and reads bytes through a small library that never waits without end. What the task makes of the sensor's bytes is a library of its own without unsafe code, tested on the development machine. It keeps a word only if its checksum is right, and a measurement only if the temperature is one at which the sensor works. A scenario that only the device runs finds that nothing answers at a wrong address, reads the sensor's serial number, and measures five times. It compares that every answer could be right, not the values, which change from run to run. Still open: a sensor that is stuck at a plausible value, values made up on the wires, and a driver shared by several sensors.

## ELI5

The board now has a small thermometer and hygrometer wired to it. One program is allowed to talk to it: it asks "how warm and how damp is it?" and gets six bytes back. Two of the bytes are a kind of seal: if a wire picked up noise, the seal does not match and the program throws the answer away. It also throws away a temperature that no working sensor could report. What it does not notice yet is a sensor that is broken in a way that still gives believable numbers.

## Context

- DeRTOS is meant for industrial sensors, and until now the board ran
  only test tasks. The user had a Sensirion SHT45 on an Adafruit board
  (with pull-up resistors and a regulator) and wired it on 2026-12-13:
  its supply input to the Nucleo's 3.3 V, so that the bus lines cannot
  go above 3.3 V whichever supply the pull-ups use; the clock line to
  pin 8 and the data line to pin 9 of port B, where the chip's first I2C
  bus can have them.
- HAZ-16: a wrong measurement is taken for a right one. The safety manual
  leaves plausibility and redundancy to the driver (SM-T12).
- The STM32U575 (reference manual RM0456, the vendor's device header):
  the I2C bus at 0x4000_5400. One register starts a transfer of up to 255
  bytes with the address, the direction and the count, and ends it by
  itself. A status register says when a byte may be written or has come,
  whether the device did not answer, and whether the bus went wrong. The
  timing is one register, written while the bus is off.
- The SHT45 (Sensirion's data sheet): address 0x44 on this board. One
  byte asks for something: 0x89 for the serial number, 0xFD for the most
  exact measurement, which takes at most 8.3 ms. The answer is two words
  of two bytes, each followed by a CRC-8 (polynomial 0x31, start 0xFF).
  Temperature is -45 + 175 · t / 65535 °C, humidity -6 + 125 · h /
  65535 %, to be cut to 0 to 100 %. It works from -40 to 125 °C.
- A first read through a throwaway program (not kept) gave the serial
  number 0x0D53FEEC with both checksums right, so the wiring, the clock,
  the pins and the timing were right before any of this was written.

## Decision

1. **The bus is a device of the machine**, named `i2c`: its registers
   (1 KiB at 0x4000_5400), no interrupt, and it works in the first sleep
   state, as the UART does. The memory protection keeps every other task
   from it (REQ-CFG-008).
2. **The board sets the bus up** in its start, before the first task:
   its clock from the chip's internal oscillator of 16 MHz (so that its
   timing does not depend on the rate of the processor), its pins open
   drain and without the chip's own pull, and 100 kHz. A task cannot
   reach those registers, and should not need to.
3. **A library for the task**, `boards/qemu/i2c`: `write` and `read` of
   up to 255 bytes at an address. Each waits for the bus byte by byte, at
   most some thousand times what a byte takes. A byte takes 90 µs, too
   short to wait for through the kernel, so the bus's interrupt is not
   used. A device that does not answer is `Unanswered`. A bus that does
   not go on or goes wrong is `Stuck`, and the bus is turned off and on
   again, which ends whatever it was doing. It is the one file of it
   with unsafe code, listed in `cargo xtask tasks` (ADR 0014).
4. **What a task makes of the bytes is a library without unsafe code**,
   `boards/qemu/sht45`: the commands, the checksum, the serial number and
   the measurement, in whole hundredths of a degree and of a percent.
   A word whose checksum is wrong is no word. A temperature outside -40
   to 125 °C is no measurement, because no working sensor reports one. It
   is tested on the development machine (in `SAFE_TESTED`, so `deep`
   seeds faults into it) and uses only what Ferrocene certifies of `core`.
5. **Scenario `sensor`, of the device alone** (ADR 0034's mechanism).
   The task `measurer` has the bus. It checks that nothing answers at
   0x45, reads the serial number, then measures five times a tenth of a
   second apart, sleeping while the sensor measures. A failed check makes
   the task print once a second, which the trace shows. What it measured
   is not printed, because it changes from run to run.

## Consequences

- A disturbed word on the bus is found: the checksum catches every error
  of up to three bits in a word. A temperature that no working sensor
  gives is found. A sensor that does not answer is told apart from a bus
  that hangs, and neither hangs the task. A run with the checksum's start
  value wrong was refused at the serial number.
- Not covered:
  - A sensor stuck at a plausible value, or one that drifts. That needs
    redundancy or a cross-check that only a product can choose: a second
    sensor, a known reference, the sensor's own heater as a test
    (SM-T12).
  - Values made up on the wires by someone with physical access. A
    checksum is not a signature (THR-15).
  - The way through `Stuck` is not run on the device. Seeing it needs a
    bus held low, which the wiring on the desk does not do.
  - Several sensors on one bus, or the bus shared between tasks. The
    first needs only more addresses. The second needs a bus driver task
    that others send to, which comes with a second sensor.
- The conversion and the checksum are pure arithmetic, small enough for
  the proven core. They stay in a tested library until a product needs
  more than tests for them.
- The device runs 16 scenarios; ci runs none of them, as before (ADR
  0032).
