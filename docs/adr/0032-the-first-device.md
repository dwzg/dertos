# ADR 0032: The first device is a fourth board for the same scenarios

Date: 2026-12-08. Status: accepted; the first step is built. The scenarios that need no driver run on the device. Drivers, sleep states, the watchdog and measurements are the steps that follow.

## TL;DR

DeRTOS runs on a real chip: an STM32U575 (Cortex-M33) on a NUCLEO-U575ZI-Q board. The board is a fourth machine next to the three emulated ones: the same scenarios, built from the same sources, must print the same lines, with the same times and the same number of kernel entries. Eleven of fifteen do; the other four need a driver for the UART or for the flash, which is not written yet. `cargo xtask board` builds a scenario, writes it to the flash of the device through its debug probe with probe-rs, runs it from the first stage and compares the output. It is not part of `cargo xtask ci`, which must pass where no board is; `ci` builds and lints for the device. The processor is given 160 MHz, and the kernel's clock counts the chip's slow oscillator of 32 kHz, because the processor's counter has only 24 bits.

## ELI5

Until now the system only ever ran inside programs that pretend to be a computer. Now it runs on a real one, the size of a fingernail, on a board on the desk. We ask of the real one exactly what we ask of the pretended ones: the same little plays, the same lines, at the same moments. Most plays already work. A few need the real computer's mouth and its notebook, which we have not learned to use yet.

## Context

Everything up to here ran in QEMU. An emulator executes the instructions faithfully enough to compare three architectures, and it leaves out what a chip adds: a clock that must be set up, flash that is not memory, a memory protection unit made of gates, time that passes while the processor computes. ADR 0004 names the Cortex-M33 as the lead target, and the plan put real hardware after the phases that need none.

The board is ST's NUCLEO-U575ZI-Q: an STM32U575ZIT6Q with 2 MiB of flash in pages of 8 KiB and 768 KiB of RAM in three blocks, an ARMv8-M memory protection unit with eight regions, TrustZone that an option bit switches on (it is off, as delivered), several stop modes, and a debug probe on the board (ST-LINK V3) that also passes a UART on to USB. The board is as delivered: its option register reads `0x1FEFF8AA`, which is no read-out protection and no TrustZone.

## Decision

**The device is a board like the others.** `boards/qemu/layout.rs` lists it with its memory, its clock rate and its devices, as it lists the emulated machines. Kernel images, tasks, systems and expected outputs are the same files. Its target is that of the emulated Cortex-M33, so the build is told which board it builds for (`DERTOS_BOARD=nucleo-u575`) and puts the result into a directory of its own (`target/nucleo-u575`). `cargo xtask` does both.

**A page is a property of the board.** The places for two systems, the first stage and the words that are kept (ADR 0030) were laid out in pages of 4 KiB, which is nothing an emulator cares about. On the device a page is what the flash erases at once, 8 KiB: the first stage has two, what it keeps has one, the list of a system and its signature have one, and a system begins at 32 KiB.

**probe-rs is the tool** (version 0.32.0; MIT or Apache-2.0). It writes the flash, starts the program and passes on what the program prints. `cargo xtask board [scenario]` packs every image of a system, its trailers and its signed list into one Intel HEX file, has it written, then lets probe-rs write and start the first stage. What is printed is compared with the file in `boards/qemu/expected`, as for an emulator, and the program's way of ending says whether it passed.

**Printing goes through the debug probe**, by the same semihosting calls as in the emulators. Every character stops the processor until the host has taken it. The kernel prints while its own clock is stopped, so the times in the output do not show it. A program that prints this way works only while a probe is attached: without one the call is a fault. That is acceptable for scenarios, which are test programs, and not for a product, which has no console in the kernel at all (the board decides what `halt` and `switched` do).

**The processor runs at 160 MHz.** The chip starts on an internal oscillator of 4 MHz. At that rate the scenarios ran correctly and printed other times than the emulators: a kernel entry took most of a millisecond, and the third task of `schedule` started at 1 ms instead of 0. The kernel image therefore sets the clock up before the kernel starts (`boards/qemu/src/nucleo.rs`): highest core voltage, the booster that the chip needs above 55 MHz, four wait cycles for flash, the first phase-locked loop at eighty times the oscillator divided by two. The first stage does not: it runs at 4 MHz.

**The kernel's clock counts 32 kHz.** The kernel's clock on Cortex-M is the processor's counter (SysTick), started at every kernel entry for the time until the next wake-up. It has 24 bits. Counting the processor's clock at 160 MHz it runs out ten times a second, and each time the kernel is entered to find nothing to do. Counting the chip's reference for it, an eighth of that, it runs out every 0.84 s: `schedule`, whose background task computes for two seconds on this chip, was entered 16 times instead of 14. The chip can give the counter its slow internal oscillator instead (LSI, 32 kHz), with which the counter lasts eight minutes and the kernel is entered only when there is something to do. `SysTick::on_reference` selects the counter's second clock; the model-checked arithmetic (REQ-CLK-001) is the same.

**Faults are the kernel's.** A task that reaches outside its memory raises a memory management or bus fault, which on this chip, as in the emulator, becomes a hard fault because the kernel enables no fault handler of its own. The kernel takes it as the fault of the task. The probe is told not to stop at hard faults.

## What ran, and what it shows

On 2026-12-08, on the board, with the expected outputs unchanged:

| Scenario | What the device adds to the emulator's evidence |
|---|---|
| `schedule` | Tasks are switched by a real timer interrupt; registers survive preemption; 14 kernel entries, none without need |
| `faults`, `isolation` | The eight regions of a real ARMv8-M memory protection unit stop reads, writes and jumps outside a task's memory, a stack overflow, and access to the processor's own registers |
| `ipc`, `notify`, `supervisor` | The same messages, notifications and restarts at the same times |
| `budget`, `timeout` | Time budgets and time limits end at the same millisecond |
| `image` | A task image with another checksum keeps the system from starting |
| `check` | The check at an interval runs on real flash |
| `selftest` | The compiled core agrees with its model on 3 046 710 cases on the processor it was compiled for; the proven SHA-256 and signature check on the chip |

In every run the first stage checks the signature of the list and the SHA-256 of every image in real flash before it starts the kernel (ADR 0029).

Three things were found on the way, none of them a fault of the kernel:

- At 4 MHz the output differs by the time that computing takes. The emulators count a nanosecond for each instruction, which no chip of this class reaches; the scenarios had that assumption built in.
- The count of kernel entries in the expected outputs assumes a counter that does not run out during a scenario. On hardware that is a property of the clock chosen for the counter.
- `selftest` starts no kernel, so it did not set the clock up and ran at 4 MHz. Setting the machine up is now a function of the board that any privileged program calls first.

## What it does not do

- **No driver for the UART or the flash.** The layout names both with their real addresses, because every scenario is built for every board. `irq` and `sleep` (UART) and `update` with `updated` (flash) do not run on the device; `cargo xtask board` has the list of those that do.
- **Nothing can be kept or updated.** The two words that the first stage keeps and the words that a system leaves it are flash on the device. The tool writes zeros there. The first stage's writes change nothing: the flash controller records a sequence error (`PGSERR`) and ignores them. So every start is a first start, no version is remembered, and the first stage is as writable as the rest. Protection against going back to an old system (REQ-UPD-002) does not hold on the device yet.
- **The first stage is slow and unprotected.** It runs at 4 MHz, and nothing write-protects its pages.
- **No sleep.** When nothing runs the processor waits for an interrupt and no more; the sleep depths of the layout are the made-up ones of the emulated machines. The counter of the processor does not run in the chip's stop modes, so a clock that does is the next step for the kernel's time (plan step 4.2).
- **The kernel's clock is as good as the slow oscillator**, a few percent by the chip's data sheet, and not measured here. Time that passes inside a kernel entry is not counted, as on the emulated Cortex-M machines (see `systick.rs`); with ticks of 31 µs up to one tick is lost at each entry.
- **A clock that does not start hangs the start.** The set-up waits for the voltage, the loop and the oscillator without a limit. The board has no watchdog yet that would end the wait (HAZ-12, HAZ-13).
- **The chip's instruction cache is off.** Every instruction is read from flash with four wait cycles; `selftest` takes five and a half minutes.
- **No measurement of current**, no instrument yet.
- **The run on the device is done by hand.** Nothing but this record and the commit message says that it passed for a given commit.
- **The names lag.** The crate and the directory are still called `qemu`, and hold a device now.

## Consequences

- REQ-PORT-002 states the equality with the emulated machines for the scenarios that need no driver; the scenarios themselves are its tests.
- `cargo xtask ci` builds and lints for the device, so its code cannot rot unseen; it takes about a minute longer on a clean build.
- probe-rs joins the tools (`docs/verification/tools.md`, `docs/verification/tool-qualification.md`). It is needed only with a board. A fault of it in writing flash is one that the first stage and the kernel look for: the signature, the SHA-256 and the checksum of every image are checked on the device at every start.
- The Cortex-M clock has a second way to be created. An emulated board never uses it; the device always does.
- The assumptions about a board in the safety manual now have a first real board to be read against; what it does not meet yet is listed above and in the hazard analysis.
