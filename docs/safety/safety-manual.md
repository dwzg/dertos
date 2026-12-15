# Safety manual

Status: second version, 2026-12-15, after the hardware phase on one
board, the NUCLEO-U575ZI-Q (STM32U575, Cortex-M33). The first version,
of 2026-12-08, was written before DeRTOS had run on a real board. No
certificate is claimed (ADR 0005).

## TL;DR

For whoever builds a product on DeRTOS. What DeRTOS guarantees holds only if the product does its part, and this is the list of that part: what a board must do, what the description of a system must get right because nothing checks it, what tasks must do themselves, what the product must add because DeRTOS does not have it, and how to build and release. Then what the system does on each kind of fault, and what is not known yet. Every condition has a number, so a product's own safety case can refer to it.

## ELI5

DeRTOS is like a very careful referee. But a referee only helps if the pitch is marked, the players know the rules and somebody brought a ball. This is the list of what you have to bring yourself, and of what the referee will do when someone breaks a rule.

## What DeRTOS provides

- **Tasks that cannot disturb each other**: each in memory of its own
  (ADR 0013, ADR 0014), talking only along declared channels and signals
  (ADR 0015, ADR 0016), with a time budget if it declares one (ADR 0020).
- **A kernel core that is proven** to do what its specification says for
  every input, without a run-time error (`docs/verification/`).
- **A known reaction to a fault** of a task or of the kernel's own memory
  (below).
- **Only a signed system starts**, none older than allowed, and a new
  system is tried before it is settled on (ADR 0029, ADR 0030).
- **The deepest sleep that the declarations allow**, and a wake-up in time
  (ADR 0019).
- **On the STM32U575, the devices that a sensor node needs**, each given
  to a task: the watchdog (ADR 0034), a counter of its oscillator to
  compare with the kernel's clock (ADR 0039), the supply monitor (ADR
  0042), an I2C bus with a driver for an SHT45 (ADR 0035), a UART with a
  slave of Modbus RTU (ADR 0048), a page for the device's key (ADR 0047).
  The board puts every program into RAM that the chip checks, if an option
  bit says so (ADR 0045), and sleeps in Stop (ADR 0036). A reference
  application puts them together (ADR 0049).

Everything runs on three emulated processors, and 23 scenarios also on
one real chip, an STM32U575, eight of them there alone (ADR 0032).

## Conditions of use

A condition is something the guarantees rest on and DeRTOS cannot check,
unless it says "checked". Sources are in brackets.

### The board

The board crate is the product's unsafe code next to the kernel. The
kernel decides; the board carries out (`Board` in `dertos-kernel`).

| No. | Condition |
|---|---|
| SM-B1 | One processor core. The kernel's state has no lock [assumptions] |
| SM-B2 | No interrupt and no exception interrupts the kernel: on Cortex-M all have one priority, on RISC-V the kernel runs with interrupts off, and interrupts are held back while the kernel starts [ADR 0007, ADR 0025] |
| SM-B3 | `halt` never returns and no task runs after it. It first sets the outputs of the product to their safe values, using only the processor and the registers of devices: it trusts no memory that is not kept twice. It takes no trap and leaves interrupts off. What it calls is part of the kernel's stack bound. Whether it then stays or resets is the product's decision [ADR 0026, REQ-KRN-003] |
| SM-B4 | `now` counts ticks and never goes back, also while the kernel runs and in every sleep state that the board uses. Kernel time begins when the kernel has started [ADR 0022, assumptions] |
| SM-B5 | `set_alarm` causes a timer trap no later than the time it is given [REQ-CLK-001] |
| SM-B6 | `claim` names the interrupt line and holds it back until `enable`; `enable` lets it through, and the line interrupts again at once if the device still raises it [ADR 0017, REQ-IRQ-004] |
| SM-B7 | `idle(depth)` puts the machine into sleep state `depth` or a lighter one, never a deeper one, and what the board needs afterwards is restored when it wakes [ADR 0019] |
| SM-B8 | The table of sleep states is true of the machine: waking from a state takes no longer than the table says, and a device works in every state up to the depth that its entry names. Measure both. If waking is slower, tasks are late by the difference; if a device stops, its driver waits for ever [ADR 0019, HAZ-23] |
| SM-B9 | `read` returns a byte of a code region with no other effect [ADR 0022] |
| SM-B10 | Everything the board keeps between two kernel entries (its clock, the values for the protection unit, counters) is kept through `Twice`. The compiler does not notice a value that is kept otherwise [ADR 0024, REQ-KRN-004] |
| SM-B11 | The memory protection of the chip does what the encoders assume: regions as fine as the description needs, registers off after reset. A task has at most four regions; more, or one that cannot be expressed exactly, stops the system before any task runs (checked) [ADR 0013] |
| SM-B12 | The machine that the build script describes exists: flash, RAM, clock rate, and for each device its registers and its interrupt line. The generator believes it [ADR 0011, ADR 0017] |
| SM-B13 | No floating-point unit in use and no switching between secure and non-secure state: the stack bound counts nine words for an exception [ADR 0025] |
| SM-B14 | Kernel, architecture and board code has no function pointer, no `dyn`, no `core::fmt` and no jump table; otherwise the stack bound cannot be computed and `cargo xtask stack` fails (checked) [ADR 0025] |
| SM-B15 | The kernel's stack lies below its variables, at the start of RAM, so that an overflow leaves RAM and faults [ADR 0025, HAZ-01] |
| SM-B16 | The first stage is at the start of flash, and that flash is protected against writing, on the STM32U575 by an option byte that the product sets for the first page alone: the first stage writes the two pages after it. Code with the rights of the kernel can take that back unless the product locks it, which can hardly be undone. The debug port is closed. Nothing checks the first stage itself [ADR 0029, ADR 0040, THR-06] |
| SM-B17 | The words that the first stage keeps can be written by the first stage only, survive a reset, and are replaced as a whole or not at all when the power fails. The first stage keeps them as a log of records in two pages, each record written twice (REQ-BOOT-006); the board erases and writes the pages as `dertos_boot::pages::Pages` says, and the product protects them against every other writer. Where the flash reports a place that it cannot read, as one may be whose writing was cut off, the first stage has a handler that goes on, as that of the NUCLEO-U575ZI-Q has (REQ-BOOT-008) [ADR 0030, ADR 0037, HAZ-26] |
| SM-B18 | Something causes the reset that starts a trial, and the reset that ends a trial which hangs [ADR 0030] |
| SM-B19 | The Cortex-M vector table has 96 interrupt lines; a machine with more changes that number [ADR 0017] |
| SM-B20 | A product that needs the watchdog from the reset on has the chip start it then (on the STM32U575 an option byte). The first stage gives everything until the feeder first runs four seconds, and the feeder then sets the times it needs; the product measures that its largest system, with its images checked by the first stage and the kernel, needs less; it decides what the system does after a reset by the watchdog, and keeps the watchdog on an oscillator that the kernel's clock does not use, or checks one against the other. On the NUCLEO-U575ZI-Q the kernel's clock counts the crystal and the watchdog the internal oscillator [ADR 0034, ADR 0036, ADR 0041, HAZ-12, HAZ-13] |
| SM-B21 | On Cortex-M the kernel image has a function `dertos_nmi` that does what `halt` does (SM-B3) and uses nothing that the kernel keeps, because it can come in the middle of a kernel entry. Without one an NMI is taken for a fault of the task that runs. Where the chip reports nothing more until a report is taken back, the board takes back those that need no halt [ADR 0038, REQ-FLT-003] |
| SM-B22 | A product on the STM32U575 has the chip check the RAM that the system uses (the option bit `SRAM3_ECC` on), and keeps every program of the system in the 256 KiB that it checks. The first stage clears that RAM before anything uses it, because the check bits fit nothing after the power comes on, and has two wrong bits raise an NMI. The kernel is started only by the first stage. With the check on, a kernel entry takes some 12 % longer, measured; the product's timing has to allow for it [ADR 0045, REQ-RAM-001] |

### The description of a system

`system.toml` is checked by the proven validator, at build time and again
before the first task runs. What follows is what the validator cannot
know.

| No. | Condition |
|---|---|
| SM-D1 | The criticality of each task says what the product means by it. A larger number is more critical; DeRTOS gives the levels no other meaning [ADR 0009] |
| SM-D2 | The budgets and periods leave every task the time it needs before its deadline. Nothing computes this [ADR 0020, HAZ-05] |
| SM-D3 | A budget is the time after which a task is wrong, with a margin: a task that uses all of it is stopped, and the kernel's own time and the interrupts of other tasks' devices are charged to the task that runs [ADR 0020, HAZ-25] |
| SM-D4 | A task without a budget runs as long as it is the most urgent one that can. Which tasks may be without one is decided in a review [THR-04] |
| SM-D5 | The two numbers of `check` are chosen together. `bytes`, what one check reads of the images, from how long interrupts and tasks may wait: on the NUCLEO-U575ZI-Q at 160 MHz a check of 2048 bytes keeps them waiting for 0.9 ms and one of 256 for 0.16 ms, measured. `every`, the time between two checks, from the time within which the product must react: a changed image runs until it is found, which takes up to two rounds, and a round is `every` times the number of parts of all images (the length of each divided by `bytes`, rounded up). If the stored length of an image is what has changed, its whole region may be read first, so a region much larger than its image makes that case slow. `every` is longer than a check takes on the board, with room for the tasks: otherwise a check is due again when one ends, and no task runs any more. Without `check`, images are checked at the start only [ADR 0026, ADR 0036, HAZ-11, HAZ-17] |
| SM-D6 | `latency` of a task is the longest wake-up that it and the tasks it serves tolerate. It counts only while the task waits for a message [ADR 0019] |
| SM-D7 | A task that is given a device which can reach memory by itself is as critical as that memory [ADR 0017, THR-11] |
| SM-D8 | A task whose fault means the safe state (`fault = "halt"`) can cause the safe state at will. The validator allows it only for the most critical tasks (checked); the product trusts that task with it [ADR 0018, THR-13] |
| SM-D9 | Signals are reviewed: one that sets, for a supervisor, the bits that a fault sets looks like that fault, and one from a less urgent to a more urgent task can delay the tasks between them [ADR 0016, ADR 0018] |
| SM-D10 | A notification does not say who set it. If that matters, each sender has bits of its own [ADR 0016, THR-05] |
| SM-D11 | A supervisor has an entry of its own that says what its fault means; while it is stopped, its tasks stay stopped [ADR 0018, HAZ-22] |
| SM-D12 | The update words are given to one task, and a newer release has a greater version. Version 0 can start, but cannot be tried or called good [ADR 0030] |
| SM-D13 | The sizes of stack, code and data are declared, not measured. No tool bounds the stack of a task: an overflow is a fault of that task, and what that means is its entry's [ADR 0014, ADR 0025] |
| SM-D14 | A device that cannot wait for one kernel entry and for the more urgent tasks has hardware that buffers. No handler of a task interrupts the kernel [ADR 0017] |

### Tasks, drivers and supervisors

| No. | Condition |
|---|---|
| SM-T1 | A task and every library it links contain no unsafe code (checked by `cargo xtask tasks`; an exception is a line with its reason in `xtask/src/tasks.rs`, and is reviewed) [ADR 0014] |
| SM-T2 | A driver brings its device to a known state at every start. A restart renews the task, not its device and not shared memory [ADR 0018, HAZ-22] |
| SM-T3 | A client deals with a message that fails: the server has faulted [ADR 0015, REQ-IPC-003] |
| SM-T4 | A server does not trust what a message says. The kernel vouches for who sent it and that a channel allows it, no more [ADR 0015, THR-05] |
| SM-T5 | A task that must not miss a single event uses messages. Notifications are not counted, and a task tolerates one without a cause [ADR 0016, HAZ-20] |
| SM-T6 | A driver lets its interrupt through again only when the device has taken it back, and lets it through again after a restart [ADR 0017] |
| SM-T7 | A driver whose device must keep working while it waits, waits for a message, not for a time [ADR 0019] |
| SM-T8 | A supervisor counts restarts and decides when to give up; it gives up by stopping itself. The kernel has no counter. It learns which task faulted, not why [ADR 0018] |
| SM-T9 | A task that falls silent without faulting is noticed by another task, which waits for its sign of life with a time limit. The kernel supervises no deadline [ADR 0021, HAZ-18] |
| SM-T10 | The system on trial calls itself good only when it works well enough to receive the next update. A system that wrongly does so is settled on [ADR 0030, HAZ-26] |
| SM-T11 | No task is given the flash or its controller: a task that receives a system leaves it where the first stage installs it from, and asks; only the first stage writes the second place (REQ-BOOT-007). Whoever asks for a system to be tried asks in the same run for it to be installed: a list whose writing the power cut off is then written anew. On the NUCLEO-U575ZI-Q the controller erases any page it is told to, so a task that had it could erase the first stage and what it keeps [ADR 0030, ADR 0037, assumptions] |
| SM-T12 | Faults of the sensor element and of devices are found by the driver: plausibility, redundancy. The example driver of the SHT45 refuses a word with a wrong checksum and a temperature outside the sensor's range, and nothing more: a sensor stuck at a plausible value, or one that drifts, needs a second sensor, a known reference or a test of the element that the product chooses [ADR 0010, ADR 0035, HAZ-16] |
| SM-T13 | A task gives up the processor before its budget is used up, and its function never returns [ADR 0014, ADR 0020] |
| SM-T14 | A master of the Modbus slave writes a new challenge that nobody can guess into the two holding registers before it reads, and takes a measurement only from an answer with all fourteen input registers whose CRC is right, whose tag is right over that challenge, whose number of the start is not zero, and whose numbers of the start and of the measurement, as a pair, are greater than those of the last answer it took [ADR 0048, THR-16, HAZ-27, REQ-BOOT-010] |

### What the product adds

DeRTOS does not have these, or has them only as devices that the
product has to use and set: on the STM32U575 the watchdog, the second
clock, the supply monitor and RAM that the chip checks. The reference
application (ADR 0049) shows one way to use the first three.

| No. | Condition |
|---|---|
| SM-P1 | A watchdog on a clock of its own, with a window, fed only while every critical task meets its deadline. It is the only answer to a kernel that hangs, a trap inside the kernel, a first stage that hangs, a system on trial that hangs, and a task without a budget that hangs. On the STM32U575 DeRTOS gives the chip's watchdog to one task as a device, with a library that starts and feeds it (ADR 0034); which task, what it checks before it feeds, and the two times are the product's. The reference application (ADR 0049) shows one way: the task that feeds it does so only on the sign of life of the task that measures and while the clocks agree [HAZ-12] |
| SM-P2 | A comparison of two independent clocks, by a task whose fault means the safe state: not feeding the watchdog is no answer to a watchdog whose own clock has stopped. On the STM32U575 DeRTOS gives a task a counter of the watchdog's oscillator as a device (ADR 0039); which task, how often, and how far the two may be apart are the product's. The time between two comparisons is long against the time by which the task can wake late [HAZ-13] |
| SM-P3 | A supply monitor that leads to the safe state, by the most urgent task, whose fault means the safe state. On the STM32U575 DeRTOS gives a task the interrupt of the chip's monitor as a device (ADR 0042). The product chooses the voltage, and measures that its supply, once it has fallen below that, lasts longer than the longest kernel entry, the wake-up and that task together [HAZ-15] |
| SM-P4 | Tests of the memory that is not kept twice: the memory of tasks and the kernel's stack. On the NUCLEO-U575ZI-Q the chip's error correction does it, with SM-B22 [HAZ-08, ADR 0045] |
| SM-P5 | Reading back registers. At every kernel entry DeRTOS compares those of the protection unit (ADR 0043) and, on Cortex-M, the processor's settings and those that the board lists (ADR 0044). The board of a product lists its own: nothing notices one that is missing. A task that has a device checks the registers of that device [HAZ-14] |
| SM-P6 | The safe state itself (SM-B3), and what the device does when no system starts [ADR 0026, ADR 0029] |
| SM-P7 | A way to receive a whole system: a protocol, and a place where its images wait for the first stage. On the NUCLEO-U575ZI-Q the first stage has a flash driver and, when a system asks, writes the list of the received system (REQ-BOOT-007); no task writes flash (SM-T11) [ADR 0030, ADR 0037] |
| SM-P8 | A key of its own in each device, put into the page of the key when the device is made, and a closed debug port: DeRTOS keeps every task but one from reading that page (ADR 0047), but the first stage, the kernel and a debug probe can read it. The key that `cargo xtask` puts there is `TEST_KEY` of `boards/qemu/layout.rs`, which is public. TrustZone, which would keep even the kernel out, is not used [THR-01, THR-07, REQ-KEY-001] |
| SM-P9 | Redundant hardware, where faults inside the processor must be found with high coverage. One core cannot check itself fully [ADR 0010] |
| SM-P10 | Protection against an attacker who measures time or power, or who disturbs the supply or the clock while a signature is checked. Out of scope [threat model] |

### Building and releasing

| No. | Condition |
|---|---|
| SM-R1 | The tools are the pinned versions, and the settings of the compiler are those of the repository (checked by `cargo xtask tools`). A compiler changes only with the review in `docs/verification/compiler.md` repeated |
| SM-R2 | `cargo xtask ci` passes on what is released, and so do `cargo xtask deep` and `cargo xtask inject`, which `ci` does not run |
| SM-R3 | A product that needs a qualified compiler builds the same sources with one and repeats the checks. None comes with DeRTOS. For the Arm targets that is Ferrocene, run on x86-64 Linux, which qualifies the Cortex-M33's target from release 26.11.0 on: `cargo xtask qualifiable` shows that the programs build with the Rust it is made from, and `cargo xtask certified` shows that they use of `core` only what the list of that Ferrocene release certifies, `spin_loop` aside; the product repeats this with the list of the release it uses, or with the compiler's lint `ferrocene::unvalidated`, and verifies `spin_loop` and the functions of `compiler_builtins` that copy, fill and compare memory. No qualified compiler exists for the RISC-V target [ADR 0008, ADR 0033] |
| SM-R4 | A board of the product repeats what was shown on the emulated boards for its own code: the scenarios, the stack bound with its `halt`, the injection of faults into what it keeps, measured wake-up times and budgets. Sleep is shown without a debug probe, after a loss of power: a probe can keep the chip's clocks on [ADR 0036] |
| SM-R5 | The key that signs releases is made and used in a hardware module. `cargo xtask key` and its file with a counter are for development. No one-time key is ever used twice: no older copy of a key file is ever used [ADR 0028, ADR 0029] |
| SM-R6 | The key in `boards/qemu/test-key.toml` and the key `TEST_KEY` that the boards keep are public. Nothing ships with either [ADR 0029, ADR 0047] |
| SM-R7 | A key is as large as the releases it must sign: a release is signed twice, once for each place, and a first stage trusts one key for good. A leaked or used-up key takes a new first stage [ADR 0029, ADR 0030] |
| SM-R8 | A device is sent the build for the place it does not run from [ADR 0030] |
| SM-R9 | The pinned compiler makes wrong code for RISC-V of some multiplications wider than 32 bits by a constant. `cargo xtask hoisted`, part of `ci`, refuses a build for the RISC-V board that has a multiplication of the form that goes wrong, in the kernel or in a task. Code for a RISC-V processor that is built another way is searched by its maker [`docs/verification/compiler.md`] |

## What the system does on a fault

| What happens | What DeRTOS does |
|---|---|
| A task reads, writes or executes outside its memory, leaves its stack, executes an invalid instruction, panics or returns | The task is stopped. Then what its entry says: nothing more, the safe state, or its supervisor is notified and may restart it (REQ-FLT-002, REQ-SUP-001, REQ-SUP-002) |
| A task asks the kernel for what the description does not allow: a message without a channel, a notification without a signal, an answer to a task that does not wait, another task's interrupt, the restart of a task that is not its own | The same: it is stopped |
| A task with a budget has none left and still runs | The same: it is stopped (REQ-BUD-002) |
| A task waits for a task that faults | It continues, with an error (REQ-IPC-003) |
| The description of the system is not valid | No task runs: `halt` with `BadConfig` |
| An image is not what was built | No task runs, or at the next check the system stops: `halt` with `BadImage` (REQ-IMG-004, REQ-CHK-001) |
| The hardware reports that it has failed (an NMI of a Cortex-M processor) | At once, whatever runs: the board halts with `HardwareFailure` (REQ-FLT-003), if SM-B21 holds |
| A bit of RAM has changed, on the NUCLEO-U575ZI-Q with SM-B22 | One in a word: read corrected, and left in memory. Two: when the word is read, an NMI, as above (REQ-RAM-001) |
| A bit of what the kernel keeps has changed | At the next use: `halt` with `StateCorrupt`. Found: any change of one copy of what is kept twice, and a state of which one of the four checked properties is not true (REQ-KRN-003, REQ-KRN-004). Not found: the same change in both copies, a change after the comparison, the kernel's stack |
| A fault while no task runs | `halt` with `KernelFault` |
| A trap while the kernel itself runs | A loop in assembly. Only a watchdog ends it (SM-P1) |
| No task can run again | `halt` with `NothingToRun` (REQ-SLP-003) |
| The system in a place is not signed, is changed, or is older than allowed | The first stage does not start it. It starts the system of the other place if that one may start; otherwise none, and it says why (REQ-BOOT-001, REQ-BOOT-002, REQ-UPD-001) |
| A system on trial does not call itself good | The system before it starts at the next start (REQ-UPD-004) |
| The power fails during an update | The next start starts a signed system that is not older than allowed, if SM-B17 and SM-T11 hold (REQ-UPD-002, REQ-UPD-003, REQ-BOOT-006, REQ-BOOT-008). A request to install may be lost, and a system then asks again (REQ-BOOT-007) |

## Not known or not decided yet

A product has to answer these; DeRTOS does not yet.

- **Shared memory cannot be declared.** ADR 0015 points to shared memory
  for more than the four words of a message. The validator has the rule
  for it, but `system.toml` has no way to say it and the generator makes
  no shared region.
- **No method for the numbers.** Nothing says how `check`, budgets and
  periods follow from the time within which the product must react.
- **A `halt` that resets** can fault again and reset again. Whether the
  safe state must hold across a reset is the product's question.
- **Wear of the flash** that holds the first stage's words. A pair of
  records is written at every start, and its two pages last some five
  million starts at the chip's 10 000 erase cycles (ADR 0037). Whether
  that is enough, and what happens after, is the product's question.
- **No source of random numbers on the device.**
- **A repeatable build with a real key.** Two builds give the same images;
  the signature of a key that counts differs each time.
- **Output for diagnosis.** The boards print every kernel entry; on the
  device through the debug probe, which holds the processor for each
  line. Whether a product must remove that, and what it keeps instead, is
  not said.
- **The operator.** No document gives whoever runs the device a duty.

## Limits of the evidence

In short; the documents say more.

- Proven, for every input: the core. Trusted: its specifications, the
  translation to Lean, the compiler (`docs/verification/trusted-base.md`,
  `proof-audit.md`, `compiler.md`).
- Tested, not proven: the shell, the first stage around the core's
  decisions, the generator.
- Emulated only: the Cortex-M4 and RISC-V ports, and the faults that
  `cargo xtask inject` changes in running systems. On one real chip, an STM32U575, by hand (`cargo xtask board`):
  the 15 scenarios of every board and 8 of the chip alone, and runs with
  a write cut off, without the debug probe, with the first stage
  protected against writing, with the watchdog started by the reset, and
  with RAM checked by the chip. Measured there: how long a check of the
  images keeps everything waiting, and what checked RAM adds to a kernel
  entry. Not measured: current, wake-up times, coverage.
- Injected faults are counts of small samples: one bit at a time, while
  the processor waits (ADR 0023, ADR 0024).
- The hazard analysis and the threat model say for each hazard and
  threat what is covered and what is not.
