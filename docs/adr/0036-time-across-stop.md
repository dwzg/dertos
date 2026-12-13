# ADR 0036: Time across Stop

Date: 2026-12-13. Status: accepted. Built for the NUCLEO-U575ZI-Q and
tested there; the core is unchanged.

## TL;DR

On the device the kernel's clock is now the chip's real-time clock in binary mode. It is a counter of 32 bits that counts the board's crystal of 32 768 Hz and runs on while the chip is in Stop. Its alarm wakes the chip. The board uses the kernel's sleep decision for real: depth 1 is Sleep with the flash powered down, depth 2 is Stop 1. Woken, the board gives the processor its 160 MHz again before the kernel goes on. Fifteen scenarios print on the device what they print on the emulators, and `cargo xtask board` reads from the chip whether it was in Stop. It must have been exactly in the scenarios that print a sleep at depth 2. The kernel's clock no longer counts the oscillator that the watchdog counts. The exact clock showed two things that the old one had hidden: `check` asks for a check of every image more often than the device can do one, and no longer runs there; and the first line of `irq` took more than a millisecond, so it is shorter now. Still open: Stop 2, which works but leaves the debug port unreachable until a reset; how much current any of it saves (no instrument); a cross-check of the two clocks.

## ELI5

When the device has nothing to do, it can doze or fall into a deep sleep. In deep sleep its normal clock stops, so it needs a second clock that keeps ticking and can ring an alarm. We use the small clock that is meant to keep the time of day, driven by a tiny quartz crystal. The device now really falls asleep when the kernel says it may, and the alarm wakes it in time. We checked that it slept, and that everything it prints is still the same.

## Context

- Step 4.2 of the roadmap: the kernel's clock must count while the chip
  sleeps deeply, where the processor's own counter (SysTick) stops. Until
  now the board only printed the depth that the kernel decided
  (REQ-SLP-004) and never slept.
- Until now the kernel's clock on the device was SysTick on the slow
  internal oscillator (LSI), the one that the independent watchdog counts
  too (ADR 0034, HAZ-13): a stopped LSI stopped both.
- The board has the crystal of 32 768 Hz (LSE) fitted; it starts. Read
  from the chip on 2026-12-13.
- The kernel's time is 64 bits of ticks. A clock that wraps must be read
  at least once per wrap; the alarm is the only way to make sure it is.
- Two counters on the STM32U575 count the crystal in Stop (RM0456, the
  vendor's device header):
  - The first low-power timer (LPTIM1): 16 bits, it wraps every two
    seconds. Tried first: the kernel must then be woken at least once a
    second for nothing. In `schedule` a task computes for 1.8 s, so it was
    entered once more than on the emulators, and the scenario failed.
  - The real-time clock in binary mode: its sub-second register becomes a
    down-counter of 32 bits, which wraps after 36 hours. Its alarm A
    compares all 32 bits. The debug unit can stop it while the probe holds
    the processor. Its settings are in the backup domain and outlive a
    reset.
- Found on the chip while building it:
  - LPTIM1 counts the crystal only when the crystal is also given to the
    rest of the chip (LSESYSEN).
  - The real-time clock's alarm wakes the chip from Stop only when its bus
    clock is kept in Stop's autonomous mode (RCC_SRDAMR RTCAPBAMEN).
    Without it the chip slept until the probe woke it, 69 s later.
  - The alarm's flag clears some cycles after it is told to. Until then it
    holds the interrupt up, and the line was pending again after the
    kernel returned: one kernel entry too many. Waiting for the flag at
    the start of an entry was not enough: about one run of `sleep` in
    eight still had an entry too many.
  - The crystal is exact; the internal oscillator that SysTick counted
    before runs some per cent slow. With the crystal, the first line of
    `irq` (four bytes, three kernel entries each, and the entries that
    start the system) took 1.07 ms on the device, and its times came out
    a millisecond late. Counted in processor cycles it took as long before;
    the slow oscillator had hidden it.
  - After the chip has been in Stop 2, the debug probe reaches it to the
    end of the run, but its next connection fails until the chip is reset.
    A reset clears the flag that says the chip was in Stop. In Stop 1 the
    probe reaches it as before. No erratum of the chip found for it.

## Decision

1. **The kernel's clock on the device is the real-time clock in binary
   mode** (`dertos_arch_cortex_m::rtc`). The counter runs freely and is
   never stopped. The clock reads it the other way up and adds what has
   passed since the last reading to the 64-bit time. The alarm is set no
   more than half a wrap ahead (2^31 ticks, 18 hours), so two readings are
   never a wrap apart.
2. **The arithmetic is in pure functions, model-checked** as for the other
   clocks (REQ-CLK-001): what has passed between two readings; where the
   alarm goes (never later than the wake-up, exact within reach, never
   further than half a wrap); whether a target is reached; whether an
   alarm is so near that the kernel waits for it.
3. **The alarm is settled once per entry, where it is set.** A new alarm
   takes effect a little after it is written, and the chip has no flag
   that says when. So an alarm less than four ticks away, or due, is the
   kernel's: the real-time clock's alarm is turned off, the kernel waits
   for the time and makes the clock's line pending itself. Any other alarm
   is the real-time clock's: its flag is cleared, and what the line still
   holds of an alarm that came before is cleared too, since nothing can
   have come for the new one yet. The line is pending when the entry ends
   exactly when the alarm is due: an alarm comes neither late nor early,
   nor twice.
4. **The clock's interrupt is a timer entry, not a device's.** The board
   answers "no device" when the interrupt being served is the clock's line.
5. **Time in ticks of the crystal.** The machine declares 32 768 Hz. Tasks
   turn milliseconds into ticks rounded up, so that a task never wakes
   early. The board prints ticks as milliseconds rounded down, one tick
   late where the rate is no multiple of 1000, so that a wake-up at a
   whole millisecond prints as that millisecond. The expected outputs stay
   those of the emulators.
6. **The sleep states of the device** (`nucleo::sleep`, `nucleo::awake`):
   - depth 0: the processor waits (`wfi`);
   - depth 1: it waits with the flash powered down;
   - depth 2: Stop 1. The chip wakes on the oscillator it started on; the
     board gives the processor its 160 MHz again before the kernel goes on.

   The declared waking times stay those of the emulated boards (1 ms and
   5 ms), so that the kernel decides as there. The chip wakes faster,
   which is the safe side (REQ-SLP-002).
7. **Stop 1, not Stop 2, for now.** Stop 2 would use less current, and the
   scenarios pass with it. But `cargo xtask board` could then no longer
   connect after a run without a reset, and could not read whether the
   chip slept.
8. **While the debug probe holds the processor, the real-time clock
   waits**, as SysTick did, and the probe keeps its connection in Stop. A
   chip without a probe is not affected.
9. **`check` does not run on the device.** It has the kernel check every
   image every 4 ms, and a check takes 5.3 ms there (175 ticks, measured):
   after the first check the kernel did nothing but check, and the run
   ended at its time limit. SysTick stood still while the kernel ran, so
   before this the device never saw how long a check takes; the RISC-V
   machine, whose clock runs freely too, takes about 1 ms. A check split
   over several entries (ADR 0026) would let it run. The lesson for a
   product is a condition of use (SM-D5).
10. **The first line of `irq` is two bytes**, on every board, so that it
   is out within the first millisecond with room to spare (about 0.8 ms on
   the device). Its expected output has six kernel entries fewer.
11. **The chip says whether it slept.** Before every run `cargo xtask
   board` clears the chip's Stop flag; afterwards it reads it. It must be
   set exactly when the scenario prints a sleep at depth 2. A run that the
   watchdog ends is not checked: the reset clears the flag.

## Consequences

- The kernel's clock and the watchdog count different oscillators
  (HAZ-13): the crystal and the LSI. A stopped crystal stops the kernel's
  time; the watchdog then resets the chip, because the feeder no longer
  wakes. A stopped LSI stops the watchdog, which nothing notices yet: a
  cross-check of the two needs a task that measures one against the
  other.
- The kernel is entered at least every 18 hours, also with nothing to
  wake.
- The device runs the kernel's sleep decision for real (REQ-SLP-005).
  `faults`, `ipc`, `notify`, `isolation`, `sleep`, `supervisor`, `window`,
  `sensor`, `budget` and `watchdog` sleep in Stop.
- The device runs fifteen scenarios, not sixteen: `check` is out until a
  check can be split.
- What it saves is not known: there is no instrument for current on the
  desk (step 4.4). The statement stays "the chip is in Stop while the
  kernel lets it", not a number of microamperes.
- The real-time clock is no longer free for the time of day. A product
  that needs both would keep the time of day as an offset to the kernel's
  time.
- Open:
  - Stop 2, with a runner that reconnects under reset and learns some
    other way that the chip slept;
  - the waking time of the chip, measured, in place of the declared 5 ms;
  - devices that work in Stop on their own (autonomous mode): the UART and
    the I2C bus keep a task that waits for them at depth 1.
