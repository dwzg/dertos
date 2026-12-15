# ADR 0036: Time across Stop

Date: 2026-12-13. Status: accepted. Built for the NUCLEO-U575ZI-Q and
tested there; the core is unchanged. Changed on 2026-12-14: Stop 2 in
place of Stop 1, the board no longer keeps clocks on in Stop, and `check`
runs on the device (decisions 7, 8, 9 and 12).

## TL;DR

On the device the kernel's clock is now the chip's real-time clock in binary mode. It is a counter of 32 bits that counts the board's crystal of 32 768 Hz and runs on while the chip is in Stop. Its alarm wakes the chip. The board uses the kernel's sleep decision for real: depth 1 is Sleep with the flash powered down, depth 2 is Stop 2. Woken, the board gives the processor its 160 MHz again before the kernel goes on. The scenarios print on the device what they print on the emulators, and `cargo xtask board` reads from the chip whether it was in Stop. It must have been exactly in the scenarios that print a sleep at depth 2. While the debug probe is connected it keeps the chip's clocks on in Stop, so these runs show that the software does the right thing, not that the chip sleeps and wakes for real. One more run shows that, `cargo xtask board alone`: the probe starts a program and lets go, the chip sleeps in Stop 2 for a second and wakes in time, and the probe comes back for the result. The trial that this run grew out of showed a fault of ours: the board itself told the chip to keep its clocks on, and a device would never have reached Stop 2. The kernel's clock no longer counts the oscillator that the watchdog counts. The exact clock showed two things that the old one had hidden: `check` asked for a check of every image more often than the device can do one, and did not run there until the check was split into parts (ADR 0026); and the first line of `irq` took more than a millisecond, so it is shorter now. Still open: how much current any of it saves (no instrument); a cross-check of the two clocks.

## ELI5

When the device has nothing to do, it can doze or fall into a deep sleep. In deep sleep its normal clock stops, so it needs a second clock that keeps ticking and can ring an alarm. We use the small clock that is meant to keep the time of day, driven by a tiny quartz crystal. The device now really falls asleep when the kernel says it may, and the alarm wakes it in time. We checked that it slept, and that everything it prints is still the same. The tool that we watch it with keeps it half awake, so we also let it sleep with nobody watching, and found that we had told it to stay half awake ourselves. We no longer do.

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
    compares all 32 bits: the mask of the sub-second register, MASKSS, is
    set to 32. The vendor's header gives that field four bits (24 to 27),
    which cannot hold 32; on the chip it holds it (the register reads back
    `0x20` in bits 24 to 31), and the alarm comes when it must, so the
    field is wider than the header says. A match is an equality: an alarm
    written after its target has passed comes a whole wrap later, which
    is why a near one is the kernel's (decision 3). The debug unit can stop it while the probe holds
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
- Found on 2026-12-14:
  - What keeps the probe out after Stop 2 is not that the chip was in it,
    but that its power controller is still told of it (PWR_CR1 LPMS). Told
    of it for the sleep only, the chip answers as after Stop 1.
  - The chip has a bit that keeps its clocks on in Stop for the debugger
    (DBGMCU_CR DBG_STOP). The probe's software sets it when it connects,
    and the board set it too. While it is set the second low-power timer,
    which Stop 2 stops, counts on. So no run with the probe has ever shown
    a real Stop, neither Stop 1 nor Stop 2, and the flag that says that
    the chip was in Stop is set all the same.
  - A trial without the probe (see below) showed the chip in Stop 2 for
    real when the bit is clear, and not when the program sets it.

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
   that says when. So an alarm at most four ticks away, or due, is the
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
   - depth 2: Stop 2. The chip wakes on the oscillator it started on; the
     board gives the processor its 160 MHz again before the kernel goes on.

   The declared waking times stay those of the emulated boards (1 ms and
   5 ms), so that the kernel decides as there. The chip wakes faster,
   which is the safe side (REQ-SLP-002).
7. **Stop 2, told to the power controller for the sleep only.** The board
   takes it back when the chip has woken, so that the probe can connect
   after a run and read whether the chip was in Stop. Until 2026-12-14 it
   was Stop 1, because the board told the power controller once, at the
   start.
8. **While the debug probe holds the processor, the real-time clock
   waits**, as SysTick did. A chip without a probe is not affected.
   Keeping clocks on in Stop is left to the probe: the board does not set
   DBG_STOP. This decision used to say that it does, and that a chip
   without a probe is not affected. That was never tested, and wrong.
9. **`check` did not run on the device at first.** It had the kernel check every
   image every 4 ms, and a check takes 5.3 ms there (175 ticks, measured):
   after the first check the kernel did nothing but check, and the run
   ended at its time limit. SysTick stood still while the kernel ran, so
   before this the device never saw how long a check takes; the RISC-V
   machine, whose clock runs freely too, takes about 1 ms. Since 2026-12-14
   a check reads a part of the images (ADR 0026, decision 8), and the
   scenario runs on the device as on the other boards. The lesson for a
   product is a condition of use (SM-D5).
10. **The first line of `irq` is two bytes**, on every board, so that it
   is out within the first millisecond with room to spare (about 0.8 ms on
   the device). Its expected output has six kernel entries fewer.
11. **The chip says whether it slept.** Before every run `cargo xtask
   board` clears the chip's Stop flag; afterwards it reads it. It must be
   set exactly when the scenario prints a sleep at depth 2. A run that the
   watchdog ends is not checked: the reset clears the flag.
12. **A real Stop is shown without the probe.** First by a trial that is
   not in the repository (2026-12-14). A build of `sleep` whose last
   sleep takes a second counts the ticks of two counters on the crystal
   over its deep sleeps: the real-time clock, and the second low-power
   timer, which Stop 2 stops. It leaves the counts in the backup
   registers. The probe starts it and lets go; the chip turns the supply
   of its core off and on (Standby) before each run, and nothing touches
   it until all runs are over. Three series, the same in each:

   | DBG_STOP | Mode | Real-time clock | Low-power timer | Kernel entries |
   |---|---|---|---|---|
   | clear | Stop 2 | 32 925 | 0 | 17 |
   | set by the program | Stop 2 | 32 924 | 32 925 | 17 |

   So without the bit the timer stands still, which is Stop 2; the alarm
   wakes the chip, the time is right, and the scenario ends with the
   entries it always has. With the bit the chip stays out of Stop 2. The
   same trial ran Stop 0 and Stop 1, and the chip woke from them too; but
   the timer counts in both, so it cannot tell a real Stop there.
13. **`cargo xtask board alone` repeats it** (2026-12-14), with a program of
   its own in the place of the first stage (`boards/qemu/src/bin/alone.rs`)
   that uses the board's set-up, sleep and waking and the kernel's clock,
   but no kernel. The program waits until no debugger has the processor,
   goes through Standby, sleeps once for a second, and leaves the ticks of
   both counters in the backup registers. The clock must have counted a
   second and the timer nothing, one part in a hundred being let pass. If
   the chip does not wake, the watchdog resets it and the words are
   missing. The run failed as it must with each of three faults put into
   the board: clocks kept on in Stop (the timer counted 32 767), Stop 1 in
   place of Stop 2 (32 768), and no bus clock for the alarm in Stop (no
   result). Two faults of the program itself came to light only through
   them and through running it twice: an alarm that has come, left by the
   run before, outlives a reset and keeps the chip out of Standby; and a
   backup register written just before a reset is requested can stay as it
   was, which made every sleep look like Stop 2.

## Consequences

- The kernel's clock and the watchdog count different oscillators
  (HAZ-13): the crystal and the LSI. A stopped crystal stops the kernel's
  time; the watchdog then resets the chip, because the feeder no longer
  wakes. A stopped LSI stops the watchdog, which a task notices that
  compares the two (ADR 0039).
- The kernel is entered at least every 18 hours, also with nothing to
  wake.
- The device runs the kernel's sleep decision for real (REQ-SLP-005).
  `faults`, `ipc`, `notify`, `isolation`, `sleep`, `supervisor`, `window`,
  `sensor`, `budget` and `watchdog` sleep in Stop.
- The probe's software sets DBG_STOP. Whether it clears the bit in every
  case when it lets go, and whether a reset does, was not looked at. A
  device that a probe was connected to is sure to sleep in full only after
  it has been without power (SM-R4).
- How a probe connects to a device that is in a real Stop 2 was not tried.
  It is expected to need the reset held.
- Two trials left the chip in a state that a reset did not end. In one the
  bit was clear while the probe was connected: the window watchdog then
  ran from the first instruction on, until the chip had been in Standby.
  In the other the probe had let go and the bit was set: the debug port
  was dead until the board was without power. Why is not known. Neither
  has been seen with the settings of the board.
- What it saves is not known: there is no instrument for current on the
  desk (step 4.4). The statement stays "the chip is in Stop while the
  kernel lets it", not a number of microamperes.
- The real-time clock is no longer free for the time of day. A product
  that needs both would keep the time of day as an offset to the kernel's
  time.
- Open:
  - a whole system, with its kernel, without the probe: the trial did
    that once, the run `alone` has the board's part only;
  - the waking time of the chip, measured, in place of the declared 5 ms;
  - devices that work in Stop on their own (autonomous mode): the UART and
    the I2C bus keep a task that waits for them at depth 1.
