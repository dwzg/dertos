# ADR 0041: A watchdog from the reset on

Date: 2026-12-14. Status: accepted. Tried on the NUCLEO-U575ZI-Q. Set by
whoever makes a product; a run on request shows that it works.

## TL;DR

The watchdog of ADR 0034 runs from when a task starts it. What hangs before that, the first stage or the start of the kernel, hangs for good. The chip can start the watchdog itself at every reset, by a setting that outlives the loss of power (an option byte). Two things had to change for that. The chip gives half a second, and the first stage took five to eight: it now runs at 160 MHz in place of 4 and takes 0.2 to 0.3. And where the chip has started the watchdog, the first stage first has it wait for four seconds, which is for everything until the task that feeds it runs. `cargo xtask board watched` shows it on the device and puts the setting back. Getting back into a chip that resets itself every half second was tried before the setting was ever written.

## ELI5

A watchdog restarts the device when nobody tells it "all is well" for a while. Until now somebody had to switch the watchdog on first. If the device got stuck before that, nothing helped. The chip can also switch it on by itself, the moment it gets power. But then it wants to hear something within half a second, and our guard program at the start was far too slow for that. So we made the guard about twenty-five times faster, and the first thing it does is to ask for a little more time. Before we tried the switch we practised how to switch it off again on a device that keeps restarting, because otherwise we could have locked ourselves out.

## Context

- HAZ-12: ADR 0034 left open what happens before the feeder first runs.
- The chip (RM0456, 61.4.3): with the option bit `IWDG_SW` at zero the
  watchdog starts at every reset, with 4095 counts of an eighth of a
  thousandth of a second. Once started it stops only at the next reset,
  where it starts again. The manual has no rule against changing the bit
  back.
- The first stage checks a signature and the SHA-256 of every image, of
  both places. It ran at the 4 MHz that the chip starts with (ADR 0032).

| Scenario | First stage at 4 MHz | At 160 MHz |
|---|---|---|
| `schedule` | 4554 ms | 168 ms |
| `selftest` | 6319 ms | 253 ms |
| `update` (two systems) | 7794 ms | 281 ms |

  Measured in cycles of the processor. With the setting, and the first
  stage as it was, no system would ever have started.

## Decision

1. **The first stage runs at 160 MHz**, in every system on this board. It
   uses the board's own set-up of the clock, and the kernel finds it done.
   The instruction cache stays off until the kernel starts: the first stage
   reads back what it has written to the flash, and the cache would show
   it what was there before.
2. **Where the chip has started the watchdog, the first stage has it wait
   for 4000 ms**, before it does anything else. It asks the option byte,
   and starts no watchdog that the chip has not. The time is for the first
   stage, the start of the kernel with its check of every image, and the
   tasks until the feeder runs.
3. **The feeder stays as it is.** It sets its own times (ADR 0034) and
   does not know who started the watchdog.
4. **The product sets the option byte**, as in ADR 0040 and for the same
   reasons. While DeRTOS is developed it is off: most scenarios have no
   feeder, and the debug probe cannot write flash while the watchdog
   resets the chip.
5. **A program puts it back, not the probe.** `delivered` runs in RAM,
   gives itself four seconds, and puts this setting and that of ADR 0040
   back to what the chip is delivered with. It is started until it finds
   nothing left to do. Every run that changes a setting begins and ends
   with it.

## Evidence

`cargo xtask board watched`, on the device (REQ-WDG-003):

- A system that does not feed, and stops at its first line because no
  debugger takes it, stays as it is without the setting. With it the chip
  is reset, and the first stage has given the watchdog 4000 ms.
- The scenario `watchdog` runs as ever with the setting: the feeder takes
  the watchdog over, and stops feeding when another task hangs.

Controls: with the first stage at 4 MHz the run fails, because nothing is
ever printed. With a first stage that does not ask for more time it fails
too, because 4095 is found in place of 4000.

The way back was tried before the setting was first written, on a stand-in:
a program of a few instructions that starts the watchdog at once and then
hangs. Single accesses by the debug probe did not do: a reset came between
them, and the option bytes stayed locked. `delivered` put back the
protection of ADR 0040 under that program 17 times of 17, in five of them
without telling the watchdog first to wait for the debugger.

## Consequences

- What hangs after the reset and before the feeder runs is ended after
  four seconds, where a product sets the option byte (SM-B20). Without it
  nothing has changed there.
- **A system without a feeder cannot run on such a chip**: it is reset
  every four seconds. By the rules of ADR 0030 the first stage then goes
  back from a system on trial to the one before; that was not tried with
  this setting.
- **Four seconds may be too short** for images that fill the flash: the
  kernel's own check of them comes on top. The largest system here needs a
  fraction. A product with large images measures it.
- **A fault that comes back at every start resets the chip for ever.**
  What a system does after a reset by the watchdog is still the product's
  (SM-B20).
- The few instructions before the first stage has asked for more time have
  the half second of the chip.
- Every system on this board starts four to seven seconds sooner.
