# ADR 0034: A watchdog that a task feeds

Date: 2026-12-13. Status: accepted. Built for the NUCLEO-U575ZI-Q and
tested there; the kernel is unchanged.

## TL;DR

The independent watchdog of the STM32U575 is a device like the UART. A system's description gives it to one task. That task starts the watchdog with a longest and an earliest time between two feedings, and feeds it when its own checks pass. Fed too late or too early, the watchdog resets the chip. The kernel neither starts nor feeds it. Two scenarios that only the device runs show both ways: in `watchdog` a task hangs, its signs of life stop, the feeder stops feeding, and the chip resets. In `window` the signs come too fast, the feeder feeds too early, and the chip resets. `cargo xtask board` reads from the chip that the watchdog caused the reset, and that it caused none in any other scenario. Starting the watchdog at reset is a setting of the chip that the product makes; that a system runs with it is shown since ADR 0041. The oscillator that the watchdog counts is no longer the kernel's (ADR 0036), and a task can compare the two (ADR 0039).

## ELI5

A watchdog is an alarm clock that restarts the device unless somebody presses its button in time. We gave the button to one program, which presses it only while another program keeps saying "I'm fine". If that program falls silent, nobody presses, and the device restarts. Pressing too soon after the last time also restarts it, so a program that presses the button over and over by mistake does not fool the clock.

## Context

- HAZ-12: the processor hangs or runs something other than the program.
  Several hazards name a watchdog as the only end of a hang: a trap
  inside the kernel (HAZ-10), a first stage that hangs (HAZ-11), a task
  without a time budget that runs on (HAZ-20, HAZ-21), a system on trial
  that hangs (HAZ-26). The safety manual asked for one with a window, fed
  only while every critical task meets its deadline (SM-P1), and left
  open who feeds it.
- The user decided on 2026-12-13 that a task feeds it, rather than the
  kernel at every entry. A kernel that feeds at every entry notices only
  a kernel that hangs, not a task that does.
- The STM32U575 (reference manual RM0456, vendor's device header):
  - The independent watchdog counts down from a value of 12 bits. Its
    clock is the slow internal oscillator (32 kHz) through a divider. It
    resets the chip when it reaches nothing, and also when it is fed
    while it is still above its window value.
  - Once started, only a reset stops it.
  - The chip's option bytes say whether it starts by itself at reset, and
    whether it counts in Stop and Standby. As the board came from the
    factory, read on 2026-12-08 (ADR 0032), software starts it, and it
    counts in both modes.
  - The chip keeps the cause of each reset until it is told to forget.

## Decision

1. **The watchdog is a device of the machine**, named `watchdog`: its
   registers (1 KiB at 0x4000_3000), no interrupt, and it works in every
   sleep state. `system.toml` gives it to one task, as any device. The
   memory protection keeps every other task from it (REQ-CFG-008).
2. **A library for that task**, `boards/qemu/watchdog`: `start` with the
   longest and the earliest time in thousandths of a second (the
   oscillator divided by 32), and `feed`. It is the one file of it with
   unsafe code, listed in `cargo xtask tasks` (ADR 0014).
3. **What the feeding task checks is the system's choice.** In the
   scenarios it waits for a sign of life of another task, each until a
   time (ADR 0021). It feeds when the sign comes in time, and stops when
   one does not. A product's feeder would be its most urgent and most
   critical task, and would feed only when every critical task has given
   its sign since the last feeding.
4. **While the debug probe holds the processor, the watchdog waits.** The
   board sets this. The probe stops the processor for every character
   printed, and the watchdog would count on meanwhile. Without a probe
   nothing stops the processor, and the setting has no effect.
5. **Scenarios of the device alone.** The emulated machines have no such
   watchdog: QEMU's Arm machines have another kind, and its RISC-V
   machine has none. So a board can list scenarios of its own
   (`layout::Board::own`). Their programs are built only with the
   feature `device`, which `cargo xtask` turns on for the device alone.
   - `watchdog`: the feeder feeds ten times in 200 ms with a longest
     time of 100 ms. The worker then hangs, the feeder stops at 230 ms,
     and the chip resets.
   - `window`: with an earliest time of 10 ms, a sign of life 5 ms after
     the one before is fed, and the chip resets within the same
     millisecond. The feeder computes meanwhile and calls no kernel: at
     first the kernel printed one more line there, and in some runs the
     reset came before it (seen 2026-12-14). With the window off, that system runs to its end, which fails the scenario.
6. **The chip says what reset it.** The probe stops the processor at its
   first instruction after a reset and gives up. Before every run,
   `cargo xtask board` tells the chip to forget the causes of its
   resets. Afterwards it reads whether the watchdog caused one. It must
   have in the two scenarios above and must not have in any other.
7. **Not now:**
   - Starting the watchdog at reset. That is an option byte, which a
     product sets (since then: ADR 0041).
   - The early warning that the watchdog can give before it resets.
   - What a system does after a watchdog reset: the board does not yet
     read or report the cause.

## Consequences

- A watchdog reset now ends any of these, as far as the feeder checks:
  - a kernel that hangs after the feeder has started;
  - a trap inside the kernel;
  - a task without a budget that runs on;
  - a system that runs too fast, or a feeder that feeds in a loop.

  A system on trial that hangs is reset too. That the next start then
  goes back to the old system needs the first stage's words in real
  flash (HAZ-26), which is not written yet.
- Not covered:
  - The time before the feeder first runs (the first stage, the start of
    the kernel), unless the product has the chip start the watchdog at
    reset.
  - On this board the kernel's clock and the watchdog counted the same
    oscillator when this was decided: if it stopped, both stopped,
    sleeping tasks never woke, and nothing reset the chip (HAZ-13). Since
    ADR 0036 the kernel's clock counts the board's crystal. A stop of the
    watchdog's oscillator is still seen only if a task checks one clock
    against the other, which it can since ADR 0039.
- The device ran 15 scenarios then (16 since ADR 0035); ci runs none of
  them, as before (ADR 0032).
