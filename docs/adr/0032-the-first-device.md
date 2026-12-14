# ADR 0032: The first device is a fourth board for the same scenarios

Date: 2026-12-08. Status: accepted; the first two steps are built. Every scenario but the one that writes flash runs on the device, one of them with a driver task for the chip's UART. The watchdog followed (ADR 0034); a flash driver, sleep states and measurements are the steps that follow.

## TL;DR

DeRTOS runs on a real chip: an STM32U575 (Cortex-M33) on a NUCLEO-U575ZI-Q board. The board is a fourth machine next to the three emulated ones: the same scenarios, built from the same sources, must print the same lines, with the same times and the same number of kernel entries. Thirteen of fifteen do; the other two write flash, for which no driver is written yet. One of the thirteen has a driver task for the chip's UART: what the UART sends is heard on the serial port of the debug probe and compared apart from what is printed. `cargo xtask board` builds a scenario, writes it to the flash of the device through its debug probe with probe-rs, runs it from the first stage and compares the output. It is not part of `cargo xtask ci`, which must pass where no board is; `ci` builds and lints for the device. The processor is given 160 MHz, and the kernel's clock counts the chip's slow oscillator of 32 kHz, because the processor's counter has only 24 bits.

## ELI5

Until now the system only ever ran inside programs that pretend to be a computer. Now it runs on a real one, the size of a fingernail, on a board on the desk. We ask of the real one exactly what we ask of the pretended ones: the same little plays, the same lines, at the same moments. Nearly all plays already work, one of them with the real computer's own mouth. The last needs its notebook, which we have not learned to write in yet.

## Context

Everything up to here ran in QEMU. An emulator executes the instructions faithfully enough to compare three architectures, and it leaves out what a chip adds: a clock that must be set up, flash that is not memory, a memory protection unit made of gates, time that passes while the processor computes. ADR 0004 names the Cortex-M33 as the lead target, and the plan put real hardware after the phases that need none.

The board is ST's NUCLEO-U575ZI-Q: an STM32U575ZIT6Q with 2 MiB of flash in pages of 8 KiB and 768 KiB of RAM in three blocks, an ARMv8-M memory protection unit with eight regions, TrustZone that an option bit switches on (it is off, as delivered), several stop modes, and a debug probe on the board (ST-LINK V3) that also passes a UART on to USB. The board is as delivered: its option register reads `0x1FEFF8AA`, which is no read-out protection and no TrustZone.

## Decision

**The device is a board like the others.** `boards/qemu/layout.rs` lists it with its memory, its clock rate and its devices, as it lists the emulated machines. Kernel images, tasks, systems and expected outputs are the same files. Its target is that of the emulated Cortex-M33, so the build is told which board it builds for (`DERTOS_BOARD=nucleo-u575`) and puts the result into a directory of its own (`target/nucleo-u575`). `cargo xtask` does both.

**A page is a property of the board.** The places for two systems, the first stage and the words that are kept (ADR 0030) were laid out in pages of 4 KiB, which is nothing an emulator cares about. On the device a page is what the flash erases at once, 8 KiB: the first stage has two, what it keeps has one, the list of a system and its signature have one, and a system begins at 32 KiB.

**probe-rs is the tool** (version 0.32.0; MIT or Apache-2.0). It writes the flash, starts the program and passes on what the program prints. `cargo xtask board [scenario]` packs every image of a system, its trailers and its signed list into one Intel HEX file, has it written, then lets probe-rs write and start the first stage. What is printed is compared with the file in `boards/qemu/expected`, as for an emulator, and the program's way of ending says whether it passed.

**Printing goes through the debug probe**, by the same semihosting calls as in the emulators. Every character stops the processor until the host has taken it. The kernel prints while its own clock is stopped, so the times in the output do not show it. A program that prints this way works only while a probe is attached: without one the call is a fault. That is acceptable for scenarios, which are test programs, and not for a product, which has no console in the kernel at all (the board decides what `halt` and `switched` do).

**The processor runs at 160 MHz.** The chip starts on an internal oscillator of 4 MHz. At that rate the scenarios ran correctly and printed other times than the emulators: a kernel entry took most of a millisecond, and the third task of `schedule` started at 1 ms instead of 0. The kernel image therefore sets the clock up before the kernel starts (`boards/qemu/src/nucleo.rs`): highest core voltage, the booster that the chip needs above 55 MHz, four wait cycles for flash, the first phase-locked loop at eighty times the oscillator divided by two. The first stage does not: it runs at 4 MHz.

**The kernel's clock counts 32 kHz.** The kernel's clock on Cortex-M is the processor's counter (SysTick), started at every kernel entry for the time until the next wake-up. It has 24 bits. Counting the processor's clock at 160 MHz it runs out ten times a second, and each time the kernel is entered to find nothing to do. Counting the chip's reference for it, an eighth of that, it runs out every 0.84 s: `schedule`, whose background task computes for two seconds on this chip, was entered 16 times instead of 14. The chip can give the counter its slow internal oscillator instead (LSI, 32 kHz), with which the counter lasts eight minutes and the kernel is entered only when there is something to do. `SysTick::on_reference` selected the counter's second clock; the model-checked arithmetic (REQ-CLK-001) is the same. (ADR 0036 replaced this clock on the device by the real-time clock, and `on_reference` went with it.)

**The instruction cache is on.** Without it every instruction is read from flash with four wait cycles: `selftest` took five and a half minutes, and the sixteen bytes that `irq` sent took a millisecond. The kernel image switches the cache on once the clock is set up; `selftest` then takes three and a half minutes.

**The UART is the chip's, and its driver is the task that the emulators have.** The board gives USART1 its clock, its pin (pin 9 of port A, which the board wires to the debug probe) and its rate, 230 400 bits a second, before a task runs. That is the fastest rate that `stty` sets for a serial port on the development machine, so the tool that listens needs no code of its own for it. The task's library (`boards/qemu/uart`) has a third set of registers next to the two emulated ones; the task `irq-driver` is unchanged. An emulated UART has sent a byte as soon as it is written. A real one takes 43 microseconds, in which the kernel would run other tasks and the lines of the scenario would come in another order. So `send` waits until the byte is out and only then lets the UART raise its interrupt: the interrupt goes through the real interrupt controller and the kernel to the task, and it comes while the task runs, as in the emulators.

**What the UART sends is heard apart from what is printed.** An emulator writes both into one file, in the order in which they happen. The device has two ways out: the probe's console, which stops the processor for every character, and the probe's serial port. Which of two bytes on two ways was first cannot be told. `cargo xtask board` therefore listens to the serial port while a scenario runs and asks that the expected output is what was printed and what the UART sent, laid into each other in some way, each in its own order. Until the pin is the UART's nothing holds the wire, and the probe hears noise as bytes; the board sends a mark first (`uart`, a line), and what is compared is what follows the last mark.

**Faults are the kernel's.** A task that reaches outside its memory raises a memory management or bus fault, which on this chip, as in the emulator, becomes a hard fault because the kernel enables no fault handler of its own. The kernel takes it as the fault of the task. The probe is told not to stop at hard faults.

## What ran, and what it shows

On 2026-12-08, on the board, with the expected outputs unchanged but that of `irq` (below):

| Scenario | What the device adds to the emulator's evidence |
|---|---|
| `schedule` | Tasks are switched by a real timer interrupt; registers survive preemption; 14 kernel entries, none without need |
| `faults`, `isolation` | The eight regions of a real ARMv8-M memory protection unit stop reads, writes and jumps outside a task's memory, a stack overflow, and access to the processor's own registers |
| `ipc`, `notify`, `supervisor` | The same messages, notifications and restarts at the same times |
| `budget`, `timeout` | Time budgets and time limits end at the same millisecond |
| `sleep` | The sleep decision is the same; the processor only waits for an interrupt (below) |
| `irq` | A task without unsafe code of its own drives a real UART through its region of registers; the UART's interrupt reaches it through the real interrupt controller, held back and let through by the kernel; the bytes arrive at the other end of a wire |
| `image` | A task image with another checksum keeps the system from starting |
| `check` | The check at an interval runs on real flash |
| `selftest` | The compiled core agrees with its model on 3 046 710 cases on the processor it was compiled for; the proven SHA-256 and signature check on the chip |

In every run the first stage checks the signature of the list and the SHA-256 of every image in real flash before it starts the kernel (ADR 0029).

Five things were found on the way, none of them a fault of the kernel:

- At 4 MHz the output differs by the time that computing takes. The emulators count a nanosecond for each instruction, which no chip of this class reaches; the scenarios had that assumption built in.
- The count of kernel entries in the expected outputs assumes a counter that does not run out during a scenario. On hardware that is a property of the clock chosen for the counter.
- `selftest` starts no kernel, so it did not set the clock up and ran at 4 MHz. Setting the machine up is now a function of the board that any privileged program calls first.
- `irq` printed two lines of eleven and five bytes at time 0 and expected the tasks after them to start at 0 as well. On the chip a byte costs the time on the wire and three kernel entries, the sixteen took about a millisecond, and the same image printed 0 in one run and 1 in the next. The scenario now sends four bytes, sleeps until 10 ms and sends three more. Its expected output changed for all four boards (37 kernel entries, was 61). How much room that leaves was measured by slowing the UART down: at half the rate the scenario passed five times of five, at a quarter it failed four times of five. So a line has about twice the time on the wire to spare, and a run that takes too long prints another time and fails; it cannot pass by accident.
- A wire that nobody drives is not silent. The probe reported a handful of bytes that the chip never sent, hence the mark.

## What it does not do

- **No driver for the flash.** The layout names it with its real address, because every scenario is built for every board. `update` with `updated` does not run on the device; `cargo xtask board` has the list of those that do.
- **The UART's driver waits for each byte**, with the processor, for 43 microseconds. So `irq` does not show an interrupt that finds its task waiting. (Since 2026-12-14 the scenario `timer` does, on the device alone. What is printed stops the processor for longer than a byte takes, so it uses a timer of the chip, TIM6, which waits while the probe has stopped the processor. A task that has the device `timer` starts it and waits. The first interrupt comes while the processor sleeps; the second while another task computes, which never enters the kernel by itself and whose result must be right in the end. Six runs of six printed the same. With a wrong result, with the line not let through again, and with the interrupt not taken back, the run failed.) The driver sends and does not receive.
- **The order between what is printed and what the UART sends is not observed** on the device. Each is compared in its own order. A fault that only moved a byte of the UART past a printed line would pass here; the emulators see it.
- **Listening to the UART is written for macOS**, where the board is: the name of the probe's serial port and the way `stty` is told the port are that system's.
- **Nothing empties the instruction cache.** Nothing writes flash yet; a flash driver has to empty the cache after it has written. (Since ADR 0037 the first stage writes flash, with the cache still off; the probe read old bytes through the cache after a write.)
- **Nothing can be kept or updated.** The two words that the first stage keeps and the words that a system leaves it are flash on the device. The tool writes zeros there. The first stage's writes change nothing: the flash controller records a sequence error (`PGSERR`) and ignores them. So every start is a first start, no version is remembered, and the first stage is as writable as the rest. Protection against going back to an old system (REQ-UPD-002) does not hold on the device yet. (Since ADR 0037 the first stage keeps its words in flash with a driver of its own, and the words that a system leaves are in the backup registers: it holds now.)
- **The first stage is slow and unprotected.** It runs at 4 MHz, and nothing write-protects its pages. (Since then it runs at 160 MHz, ADR 0041, and can be protected, ADR 0040.)
- **No sleep.** When nothing runs the processor waits for an interrupt and no more; the sleep depths of the layout are the made-up ones of the emulated machines. The counter of the processor does not run in the chip's stop modes, so a clock that does is the next step for the kernel's time (plan step 4.2). Done since: ADR 0036 puts the kernel's clock on the real-time clock and the board to sleep.
- **The kernel's clock is as good as the slow oscillator**, a few percent by the chip's data sheet, and not measured here. (Since ADR 0036 it counts the crystal; the slow oscillator ran some per cent slow, which had hidden that the first line of `irq` took more than a millisecond.) Time that passes inside a kernel entry is not counted, as on the emulated Cortex-M machines (see `systick.rs`); with ticks of 31 µs up to one tick is lost at each entry.
- **A clock that does not start hangs the start.** The set-up waits for the voltage, the loop and the oscillator without a limit. The watchdog that a task starts later does not end the wait; one that the chip starts at reset would (ADR 0034, HAZ-12, HAZ-13).
- **No measurement of current**, no instrument yet.
- **The run on the device is done by hand.** Nothing but this record and the commit message says that it passed for a given commit.
- **The names lag.** The crate and the directory are still called `qemu`, and hold a device now.

## Consequences

- REQ-PORT-002 states the equality with the emulated machines for every scenario that writes no flash, and that the UART sends the same bytes; the scenarios themselves are its tests.
- `cargo xtask ci` builds and lints for the device, so its code cannot rot unseen; it takes about a minute longer on a clean build.
- probe-rs joins the tools (`docs/verification/tools.md`, `docs/verification/tool-qualification.md`). It is needed only with a board. A fault of it in writing flash is one that the first stage and the kernel look for: the signature, the SHA-256 and the checksum of every image are checked on the device at every start.
- The Cortex-M clock has a second way to be created. An emulated board never uses it; the device always does.
- The assumptions about a board in the safety manual now have a first real board to be read against; what it does not meet yet is listed above and in the hazard analysis.
