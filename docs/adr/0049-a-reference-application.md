# ADR 0049: A reference application

Date: 2026-12-15. Status: accepted and built, on the NUCLEO-U575ZI-Q.

## TL;DR

The scenario `node` is a sensor node of the kind DeRTOS is for, built only from what the earlier steps made: five tasks that measure twice a second, answer a master of Modbus RTU with the last measurement and a tag, and watch themselves. The watchdog is fed only while the measuring task gives a sign of life and its oscillator agrees with the kernel's clock. The system goes to its safe state when the supply falls, when measuring stops, or when the clocks disagree. In between, the device sleeps in Stop. `cargo xtask board node` is the master, as in the scenario `modbus`, and checks every answer. Because when the master sends depends on the computer, the order of the kernel entries differs from run to run. So the output is compared as a summary: which tasks ran, how deep the device slept, and how the system ended.

## ELI5

So far each part was tried on its own: the thermometer, the radio, the alarm clock that has to be wound, the battery warning. This is the whole device with all of them in it, working together the way a product would. It measures, it answers when asked, and if one part stops working it switches itself into a safe position instead of carrying on wrongly.

## Context

- Phase 7 asks for a reference application: one system that shows how
  the parts are meant to be used together, and that runs on the board.
- The parts exist, each with its own scenario: the sensor (ADR 0035),
  the key (ADR 0047), Modbus RTU and start numbers (ADR 0048,
  REQ-BOOT-010), the watchdog (ADR 0034), the clock cross-check (ADR
  0039), the supply monitor (ADR 0042), the image check in parts (ADR
  0026), sleep in Stop (ADR 0036). In those scenarios the watchdog was fed
  on a worker's sign of life, and the slave asked for a new measurement
  for each request.
- A product measures on its own time, not only when asked. A master must
  not be able to make it measure as often as it likes, and the sign of
  life that keeps the watchdog quiet should come from the work that
  matters.

## Decision

1. **Five tasks** (`boards/qemu/systems/node.toml`), most urgent first:
   - `guard` has the supply monitor's interrupt and stops when it comes.
   - `feeder` has the watchdog and the counter of the watchdog's
     oscillator.
   - `keeper` has the key.
   - `measurer` has the I2C bus.
   - `slave` has the UART and the start number.

   `guard` and `feeder` are the most critical tasks, and a fault of either
   means the safe state. Every quarter of a second the kernel checks the
   next 2 KiB of the images.
2. **The measurer measures every 500 ms** and keeps the last measurement.
   Between measurements it answers whoever asks with that measurement,
   from a wait with a time limit (ADR 0021). After every measurement it
   notifies the feeder, also when the sensor gave no measurement: the
   sign of life says that the task works, not that the sensor does. A
   failed measurement is answered with exception 4.
3. **The feeder feeds the watchdog at the end of each 500 ms period** if
   both of these hold, and otherwise stops:
   - a sign of life came from the measurer in that period;
   - the counter has counted 500 ms, give or take a tenth.

   The watchdog's timeout is twice the period and its window opens at half
   of it, so a feeder that is late or too eager resets the chip (ADR 0034).
4. **The slave is the slave of the scenario `modbus`**, moved into the
   library of the tasks (`modbus::serve`) so that both scenarios use the
   same code. The same goes for the measurement (`modbus::measured`). The
   master is the same, and checks the same twelve frames, challenges included.
5. **The run ends as a product's would end when it stops working.** After
   the master's frames, the slave tells the measurer to stop; no message
   stops the keeper (ADR 0047). The feeder finds no sign of life and stops, and the system goes
   to its safe state. The end is the scenario's; a product's slave would
   not stop.
6. **The output is compared as a summary** (`summary` in `xtask`). Of the
   printed lines without their times, each distinct line once, and of the
   last its reason without the count of kernel entries. The expected
   output is therefore:
   - every task ran;
   - the device slept in each of its three depths;
   - the system ended in the safe state.

   `cargo xtask board` also checks that the chip was in Stop.

## Evidence

- `cargo xtask board node`: as expected four times in a row
  (2026-12-15), in start 258, the sensor at about 21.7 °C and 63 %. Two
  answers with different measurements; the safe state after 76 or 77
  kernel entries, about 2.5 s after the start.
- Control: a measurer that gives no sign of life brings the system to its
  safe state at 500 ms, before the master's first frame, which then gets
  no answer ("frame 1: answered with []").
- Host test of the summary in `xtask`.
- The scenarios `modbus`, `clocks`, `supply` and `watchdog` still test
  each part on its own: a slave whose check is wrong, clocks that disagree,
  a supply that falls, a watchdog fed too late or too early.

## Consequences

- The reference application is a scenario of the device, not a crate of
  its own. A product copies its description and its five small programs,
  and replaces the test key and the scenario's end.
- A summary finds a task that never ran, a missing sleep depth and a
  wrong end. It does not find a wrong order. Each part's own scenario
  compares the order in full.
- What the application measures is never older than 500 ms plus the time
  of one measurement. A master that wants each answer measured anew needs
  another measurer.
- A sensor that fails does not reset the device. Its answers become
  exceptions, and the product decides what that means.
- The emulators do not run the scenario: they have no sensor, watchdog or
  supply monitor.
