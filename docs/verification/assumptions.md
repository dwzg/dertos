# Assumptions

Everything the proofs take for granted. An entry is added in the same change
as the proof that needs it.

## TL;DR

The proofs use only Lean's three standard axioms and hold for every input. The shell assumes one processor core, a kernel that is never interrupted, and timers that behave as documented.

## ELI5

This is the small print: it works as long as these things are true. We write every such condition down so that nobody is surprised later.

## Axioms

DeRTOS theorems depend only on the three standard axioms of Lean:
`propext`, `Classical.choice` and `Quot.sound`. `DeRTOS/Audit.lean` checks
this in every build. No DeRTOS-specific axiom exists.

## Modelling assumptions

| Assumption | Where it enters | Why it is acceptable |
|---|---|---|
| The Lean code in `proofs/DeRTOS/Extracted/` means the same as the Rust code in `dertos-core` | Charon and Aeneas | See `trusted-base.md`; the same functions are also exercised by host tests and Miri |
| A slice has at most `usize::MAX` elements | Aeneas's model of `Slice` | Guaranteed by Rust |
| Integer arithmetic fails on overflow instead of wrapping | Aeneas's model of `+` | The proofs show the failure never happens; release builds keep overflow checks on regardless |
| `wrapping_add` adds modulo 2^32 or 2^64, and `rotate_right` rotates | Aeneas's model of these functions of the standard library, one line each | Only SHA-256 uses them (ADR 0027); what the compiler makes of it is compared with the examples of the standard and with the model on every board |

## Preconditions of proven functions

Every function of the core, including the kernel step and the system call
decoder, is proven for every input, with these exceptions.

| Function | Proven for | Why that is every case that occurs |
|---|---|---|
| `sha256::with`, `sha256::finish` | A hash that `NONE` and `with` have made (`Hashes` in `Proofs/Sha256.lean`; `none_spec` shows that `NONE` is one, `with_spec` that `with` gives one) | The fields of a hash are private, and the core has no unsafe code: there is no other way to a hash |
| `hmac::mac` | A key made ready by `keyed` (`Ready` in `Proofs/Hmac.lean`; `keyed_spec` shows that `keyed` makes one) | The fields of a key made ready are private, and the core has no unsafe code: there is no other way to one |
| The private `kernel::fault` and `kernel::restart` | A task, the one that faults or the one that asks, that is in the table | `step` calls them for such a task only, and `step` is proven for every input |

## Hypotheses of theorems about a whole system

Some theorems say what follows when a configuration is valid, a state is
consistent, or no task can run again. `Proofs/Witness.lean` shows a system
of which the first two are true at once, with a task that waits for
another, so these theorems are not empty; the state in which the kernel
starts is consistent (`Consistent.initial`).

| Hypothesis | Where | Why it holds on a device |
|---|---|---|
| The tasks of the kernel's table have the priorities of the configuration | `Consistent.waits_upwards`, `Consistent.no_circle` | The shell copies them when it starts (`resume` in `dertos-kernel`), and what it keeps is kept twice. Tested, not proven |
| The kernel passes each entry the table that the entry before left, the time of that entry, and the same tables of the configuration | Every statement about more than one entry: that a consistent state stays one, that a task gets no more than its budget, that nothing runs again once nothing can | The shell does (REQ-SHL-001), and keeps all of it twice (REQ-KRN-004). Tested against the reference model with random sequences, not proven |
| The first stage passes each start what the start before decided to keep, and the true versions of the two places | "Never" and "at the next start" in REQ-UPD-002 and REQ-UPD-003 | REQ-BOOT-005, tested; the row on what the first stage keeps, below |

## Assumptions of the shell

The shell is tested, not proven. Its code relies on the following.

| Assumption | Where it enters | Why it holds |
|---|---|---|
| There is one processor core | The kernel state has no lock | The supported processors are single-core |
| The kernel is never interrupted | Trap handlers and the kernel glue | Cortex-M: all exceptions and all interrupt lines have the same priority, so none preempts another, and interrupts are held back while the kernel starts. RISC-V: the kernel runs with interrupts off. A trap inside the kernel stops the system |
| A function lowers the stack pointer by no more than all its instructions that lower it, added up | The bound on the kernel's stack (ADR 0025) | The compiler lowers the stack pointer where a function begins and around a call, never in a loop without raising it again; a change by an amount that is computed is refused by the check. The stack that a run uses is compared with the bound |
| A Cortex-M processor saves at most nine words when it takes an exception, and at most two exceptions come on top of the kernel | The bound on the kernel's stack (ADR 0025) | Eight words and one to align, without a floating-point unit in use and without a change between security states; only a fault of the kernel and an interrupt that cannot be held back preempt the kernel, and both end in a loop |
| Kernel time on SysTick runs slow | `systick.rs` | The counter is stopped while the kernel runs, so those cycles are not counted: little for an ordinary entry, the whole time of a check for an entry that checks the images again (ADR 0026). Acceptable on the QEMU boards. The real board has a free-running clock instead, as the RISC-V port does: the real-time clock (ADR 0036) |
| The real-time clock of the STM32U575 counts the crystal in every sleep state the board uses, its alarm wakes the chip from each, and it stands still exactly while the debug probe holds the processor | `rtc.rs`, `nucleo.rs` (ADR 0036) | Read from the chip: the counter stands while the processor is held and runs at about 32 768 per second otherwise; every scenario prints on the device what it prints on the emulators, with the chip in Stop 2 where the kernel allows it. With the probe connected the chip's clocks stay on in Stop; that the crystal is counted and the alarm wakes the chip when they really stop is shown without the probe, for Stop 2 and a sleep of a second (`cargo xtask board alone`). Which register settings the alarm needs to wake the chip was found by trial (the clock of its bus in Stop's autonomous mode) |
| An alarm of the real-time clock comes no earlier than its target, and comes once its target is reached if it was written more than four ticks before | `rtc.rs`: alarms nearer than that are waited for in the kernel | Seen on the chip; the reference manual gives no time for a new alarm to take effect |
| A SysTick alarm is at most 2^24 ticks ahead | `systick.rs` | The kernel is entered early and sets the alarm again; proven never late by Kani (REQ-CLK-001) |
| An interrupt controller keeps a line that its device still raises | `nvic/registers.rs`, `plic/registers.rs` | A line is let through after its driver has taken the interrupt back in the device, and that order is what the scenario `irq` tests. That a line which is still raised when it is let through interrupts again is what the manuals of both controllers say; it is not tested in the emulator. Real boards follow in Phase 4 |
| Waking from a sleep state takes no longer than the sleep table says, the clock keeps counting in it, and a device works in every state in which the description of the machine says it does | The sleep table and the depths of the devices, which the generator turns into the depth of each task (ADR 0019) | The emulated machines only wait, whatever depth they are told. On the real board the clock counts in every state (ADR 0036), the UART and the I2C bus are declared for the lightest state only, and waking is not measured; it is declared as 1 ms and 5 ms, far above the chip's data sheet |
| The code regions of a valid configuration can be read byte by byte, and reading them has no effect | `Board::read`, for the check of the images (ADR 0022) | They are flash, or RAM that stands in for it. The read is volatile, which Rust defines for memory that is no object of the program, also at address zero; part of the kernel's own image is such objects, which are only read |
| The flash from the list of the images to its end can be read byte by byte, none of it is at address zero, and nothing writes it while the first stage runs | `first` of a board, which hands the check slices of it (ADR 0029) | The first stage itself lies at the start of the flash, so what follows it is not at zero; it runs alone, with interrupts off, before the kernel |
| What the first stage keeps is replaced as a whole or not at all, nothing else writes it, and it and the words that a system leaves are still there after a reset | `Words` of a board, which `dertos_boot::start` reads and writes (ADR 0030) | What the first stage keeps is a log of records in two pages, whole or not by a checksum (REQ-BOOT-006, ADR 0037): on the emulated boards in memory that the emulator keeps over a reset, on the NUCLEO-U575ZI-Q in flash. The words that a system leaves are that memory on the emulated boards and the backup registers on the device, which a reset leaves alone. Nothing protects any of it against other writers: the chip can protect the first stage itself (ADR 0040), but not what the first stage has to write |
| Flash written into a place that reads as erased holds what was written or reads back otherwise; an erased page reads as erased everywhere; a write or an erase that the power cuts off leaves anything in the places it touched, which may read otherwise every time, and nothing elsewhere; a place that has read as erased does not read as a whole record later unless it is written; nothing changes both copies of a record between two starts | `dertos_boot::pages`, whose test cuts the power in six ways in every write and erase (REQ-BOOT-006, ADR 0037) | RM0456 for the STM32U575; seen on the chip: a place that the probe wrote with 0xFF takes nothing until its page is erased, which the read-back covers. On the device a place cut off while it was written can fail the flash's own check when read: the first stage goes on with what it read, which its checksum or signature refuses (REQ-BOOT-008, `cargo xtask board cut`). That was tried with writes cut off by a reset of the chip, not by a loss of power, and not with an erase that was cut off. The flash corrects one bit that changes later; with two the other copy counts |
| A system writes only the place that it does not run from | The proof that a system may start at the next start too (REQ-UPD-003) is about the two places as the first stage found them | No task is given the flash: the first stage writes the list of the second place when a system asks (REQ-BOOT-007, ADR 0037), and memory protection keeps every task out of the flash but its own code. The kernel image is privileged and could write any of it |
| A kernel can be started by its vector table (Cortex-M) or its first instruction (RISC-V), as after a reset | `first::enter` of the architectures | The kernel's reset code sets up everything that it uses and assumes nothing of what ran before; every scenario starts this way |
| The time of the RISC-V machine can be set | `clint.rs`, when the kernel has started (ADR 0022) | The counter `mtime` of a CLINT can be written; the scenarios, whose times are the same on every machine, show that the emulated one obeys |
| A time budget is as exact as the kernel's clock and the way into the kernel | The accounts of the tasks (ADR 0020) | A task is charged from one reading of the clock to the next. The time from the timer's interrupt to that reading is not limited by the budget, and the time that the kernel needs is charged to the task that runs next, or to nobody where the clock stops meanwhile (the SysTick machines above). Not measured yet: on a real board both are measured before budgets are relied on |
| QEMU with instruction counting is a fair model of the timers | Reference scenario | Times in the trace are compared in milliseconds, far above what the model could get wrong. On the real board the same times are printed once the processor is fast enough and its counter does not run out (ADR 0032) |
