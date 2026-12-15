# Progress: what each phase built

## TL;DR

DeRTOS is built in phases. Phases 0 to 3 are complete: the tools, boot and scheduling, isolation, and communication between tasks. Of phases 4, 5 and 6 (energy, safety mechanisms, security) everything is built that an emulator allows; what is left needs a real board, and the phase on one (a NUCLEO-U575ZI-Q) has begun. Phase 8 (assurance) has second versions of the safety manual and the assurance case, phase 9 (qualifying the tools ourselves) is in work with its research step paused, and phase 7 (the sensor stack) has its first example driver, on the board, HMAC in the proven core, a key that one task keeps, a slave of Modbus RTU whose answers carry a tag over the master's challenge, and a reference application. Since 2026-12-15 the work is paused: every open item waits for material that is not here yet (see "Paused" at the end). This document says for each phase what was built, where the decision is recorded, and what was left open. The short form is the roadmap in `README.md`.

## ELI5

Think of a house that is built floor by floor. This is the builder's notebook: for every floor, what was finished, which drawing it follows, and what could not be done yet because the ground outside is still missing. Here the missing ground was a real circuit board; the house stood in a simulator, and now the first rooms are being tried on a real board.

## How to read this

Each phase names its decisions by their record in `docs/adr/`. A requirement
has the form `REQ-…` and is in `docs/requirements/`; a hazard (`HAZ-…`) is in
`docs/safety/hazard-analysis.md`, a threat (`THR-…`) in
`docs/security/threat-model.md`. "Open" means not built; where nothing else
is said, it waits for the phase with real hardware.

## Phase 0 and 1: foundations, boot and scheduling (done)

- The split into a proven core and a thin shell (ADR 0001), the tools
  (ADR 0002), the static design (ADR 0003), the three targets (ADR 0004).
- The core as a state machine in safe Rust, translated to Lean by Aeneas
  and proven: which task runs next, sleeping until a time, a fault of a
  task. The kernel never sleeps past the earliest wake-up time.
- A shell for Cortex-M33, Cortex-M4 and RISC-V, without a periodic tick
  (ADR 0007). The same scenario gives the same trace on three emulated
  boards.
- A second, independent model of the core, compared with it by Kani and by
  tests; requirements traced to code, theorems and tests, with a lock file
  that fails when one changes without the others; planted faults that the
  checks must find (`cargo xtask deep`); the compiler argument (ADR 0008).

## Phase 2: isolation (done, 2026-12-06)

- A system is described in `system.toml` and generated from it. The
  validator of the description is in the core and proven; it runs at build
  time and again at boot (ADR 0009, ADR 0011).
- The registers of a task are kept in kernel memory (ADR 0012).
- Memory protection on all three architectures: a task that reads another
  task's memory, writes the kernel's, executes its data or overflows its
  stack is stopped (ADR 0013).
- The kernel checks at every entry that its state is one the proofs say is
  possible (ADR 0010).
- Open: the step from the tables to the registers of the protection unit
  is model-checked and tested, not proven.

## Phase 3: communication (done, 2026-12-07)

- Every task is a program of its own, with its own flash, without unsafe
  code (ADR 0014).
- Messages of four words with an answer, only to a more urgent task, which
  is proven to rule out tasks that wait for each other (ADR 0015).
- Notifications in any direction that the description allows (ADR 0016).
- A device given to one task, with its interrupt as a notification
  (ADR 0017).
- What a fault means is declared for each task: stop, safe state, or a
  supervisor that may restart it (ADR 0018).
- An interrupt that wakes a waiting task is tested on the development
  machine and on the device (`timer`), because the emulated device answers
  at once. Open: a restart renews a task, not its device or shared memory.

## Phase 4: energy (the decision is done, 2026-12-07)

- While no task runs, the core names the deepest sleep state that the
  waiting tasks allow and from which the processor is awake in time. Proven
  (ADR 0019). The emulated boards declare two made-up states to show the
  choice; they save nothing.
- Done on the board (ADR 0036, 2026-12-13): the kernel's clock is the
  chip's real-time clock on the crystal, which counts in Stop, and the
  board sleeps as deep as the kernel decides, down to Stop 2 (since
  2026-12-14).
- Open: measured currents (there is no instrument), the chip's real
  waking time.

## Phase 5: safety mechanisms (done as far as an emulator allows, 2026-12-07)

- Time budgets: a task that still runs when its budget is used up is
  stopped, as for any other fault (ADR 0020).
- Waiting for a message until a time (ADR 0021).
- A checksum of every image, checked before the first task runs
  (ADR 0022), and again at an interval that the description names, together
  with the registers kept of every task (ADR 0026).
- Faults injected into running systems: single bits changed in images and
  in the kernel's memory, with a report of what becomes of each
  (ADR 0023).
- Everything the kernel keeps between two entries is kept twice and
  compared (ADR 0024).
- A bound on the kernel's stack, read from every image (ADR 0025).
- Left for real hardware: a watchdog on an independent clock and a
  cross-check of the clock, both built since (below); a supply monitor,
  tests of real memory, read-back of device registers, and the safe state
  of a real product, all open.

## Phase 6: security (done as far as an emulator allows, 2026-12-08)

- SHA-256 in the core, proven against FIPS 180-4 (ADR 0027).
- The check of an LMS signature in the core, proven against RFC 8554
  (ADR 0028).
- A first stage that starts a system only if the list of its images is
  signed and every image is the one listed (ADR 0029).
- Two places for a system, and a version: which system starts after an
  update is decided by a proven function of the core, so that an older one
  never comes back and a loss of power never leaves a device that does not
  start (ADR 0030).
- Open: nothing protects the first stage (since then: ADR 0040, below) or
  the words it keeps; nothing installs a whole system yet; the key on the emulated boards is a public
  test key, and a real one belongs in a hardware module. A service that
  keeps keys for one task comes with the first protocol, in phase 7.

## Phase 7: sensor stack (begun, 2026-12-13)

Driver interfaces, example drivers, one industrial protocol, a reference
application.

- Begun early, on the real board: a first example driver, for an SHT45
  on the chip's I2C bus (ADR 0035, under the hardware phase below).
- Done (ADR 0046, 2026-12-15): HMAC-SHA-256 in the proven core, for a
  key of 32 bytes, proven equal to RFC 2104 and compared with a second
  statement on every board. The protocol is chosen: Modbus RTU on the
  serial port, its answers with an HMAC tag (the user let me choose).
- Done (ADR 0047, 2026-12-15): a device keeps its key in a page of flash
  that one task is given as the device `key`; that task answers others
  with HMAC tags bound to the asking task, and any other task that reads
  the page is stopped. Scenario `keys` on three emulated boards and the
  device. The key that `cargo xtask` writes there is public.
- Done (ADR 0048, 2026-12-15): Modbus RTU. The library `dertos-modbus`
  answers function 4 and the exceptions, and ignores a wrong check or
  another address. On the device a slave task hears a frame whole (the
  UART keeps eight bytes and counts the silence that ends a frame) and
  answers with a new measurement of the SHT45, its number and a tag from
  the keeper of the key. `cargo xtask board modbus` is the master on the
  probe's serial port and checks every answer and silence itself; only
  the order of kernel entries is compared there. Controls: another key,
  and a slave without its check, each fail.
- Done (2026-12-15): every start has a number (REQ-BOOT-010). The first
  stage writes a pair of records at every start, not only when what it
  keeps changes, and the pair's number, greater than every start's before
  across a loss of power, is the start's; on the device it is left in a
  backup register. The Modbus answers carry it under the tag, so an answer
  from an earlier start is refused (THR-16). Five million starts before the
  two pages wear out.
- Done (ADR 0049, 2026-12-15): a reference application, the scenario
  `node` on the device. Five tasks: the measurer measures every 500 ms and
  answers with the last measurement; the slave of Modbus RTU and the
  keeper of the key are those of `modbus`; the feeder feeds the watchdog
  only on the measurer's sign of life and while the clocks agree; the
  guard waits for the supply to fall. It sleeps in Stop in between and
  ends in its safe state when measuring stops. Since the master's timing
  varies, only a summary of the output is compared: which tasks ran, the
  sleep depths, the end.
- Done (ADR 0048, 2026-12-15): a challenge from the master. The library
  also answers function 6, writing a holding register; the slave has two,
  for a challenge of 32 bits, and the tag covers it. `cargo xtask board`
  writes a random challenge before each read and checks the tag over it,
  so an answer held back from before is refused (THR-16). Control: a slave
  that leaves the challenge out of the tag is refused.
- Open: driver interfaces (wait for a second driver to show what they
  share), a bus shared by several sensors (needs more sensors on the
  board).

## Phase 8: assurance (first versions 2026-12-08, second 2026-12-15)

- A proof audit: every proven requirement read against its specification
  and its theorem by readers who did not write them, with fourteen findings
  fixed or recorded (`docs/verification/proof-audit.md`).
- Why the compiler is trusted as far as it is, with a review of its open
  miscompilation reports (`docs/verification/compiler.md`).
- A safety manual for whoever builds a product on DeRTOS
  (`docs/safety/safety-manual.md`).
- An assurance case: every claim with its evidence and with what is open
  (`docs/assurance-case.md`).
- Done (2026-12-15): second versions of the safety manual and the
  assurance case, after the hardware phase on one board: what runs on the
  chip and what was measured there, the devices that a product has to use,
  the wear of the flash in numbers, and what is still emulated only.
- Done (2026-12-15): the proof audit a second time, of what was proven
  or model-checked since the first: HMAC-SHA-256 and the real-time clock.
  Ten findings, no wrong theorem: a theorem for keys shorter than 32
  bytes, a model check from the wake-up to the alarm, a keeper of the key
  that no message stops, a register field that the chip shows wider than
  the vendor's header, and wording.
- Open: the proof audit again before a release; a mapping to the
  clauses of IEC 61508-3 and IEC 62443-4-2; a review by someone
  independent of the project, which the project cannot do for itself.

## Phase 9: the tools are qualified by the project (in work, ADR 0031)

- Step 1, written: every tool classified, with what catches its faults and
  what is missing (`docs/verification/tool-qualification.md`).
- Step 2, done on 2026-12-09 (`docs/verification/compiler.md`). `cargo xtask
  compiler` builds the pinned compiler from its source and runs its own
  tests: all pass on the machine that builds; for the three targets and
  with the settings of the build 1203 fail, each with a written reason,
  none a fault of the compiler that concerns the shipped code. It then
  runs the 2789 tests of the `core` library for a Linux twin of each
  target under the emulator's user mode: all pass with the settings of
  the build. Built the default way one fails for RISC-V, and it led to a
  fault of the code generator (LLVM 23.1.5) that is there with our
  settings too: some multiplications wider than 32 bits by a constant
  give a wrong product on RV32. No program of DeRTOS has one;
  `cargo xtask hoisted`, new in `ci`, searches every build, with a
  planted fault in `deep`. `cargo xtask branches` counts which way the
  branches of the core go when the scenarios run: a quarter go both ways
  in a kernel, two thirds of the lines of the source over all kernels.
  `cargo xtask constructs`, new in `ci`, lists the kinds of syntax in
  the shipped code (145) and asks for a test of each in
  `crates/dertos-constructs` (116, each with its section of the language
  specification) or a reason for none (29); `selftest` runs the tests on
  every board; three planted faults in `deep`. Open: the cause of the
  fault; the compiler built from source is not compared with the
  installed one.
- Step 3, research, stopped for now on 2026-12-09: the bytes of an image proven against a
  specification, so that the compiler leaves the argument, for Rust, C and
  C++ alike. One small function is proven as five compilers made it, and
  one function as it stands in a kernel image, with loops and a stack
  frame; and two functions of the proven core in that image against the
  models that Aeneas made of them, with the table of tasks in memory,
  the proof of one using the theorem about the bytes of the other; and
  `memset`, which the compiler brings into every image, with its three
  loops that store, and a function of the kernel outside the core that
  calls it; `memcmp`, and `memcpy` for areas that lie alike in a word;
  `Twice::get`, with a frame of its own and three calls, and `saved`,
  which calls it (`experiments/machine-code/`). The processor model under those
  proofs is still a small hand-written one. Code without a loop is walked
  through by a tactic; what holds each time round a loop is written by
  hand. For the kernel's entry (2081 instructions, 31 loops) a tool finds
  the loops in the image and writes a theorem and its proof for 30 of
  them: the loop ends and changes only the registers and, for the ten
  that store, the bytes that the theorem names. Among them are a loop
  with a loop inside, three that leave to two places, and three that
  call functions; a function is passed by a theorem of the same form,
  which four functions of the kernel have. The one loop left prints. On
  the kernel of a second system the same tool reaches 22 of 27 loops:
  the functions' theorems are about the first kernel's bytes, and one
  loop there stores in a way that the tool does not follow. A walk by
  hand uses the theorems of loops and functions, through 325
  instructions with seven loops and four calls. What a loop computes is
  in none of this, and nothing proves the entry yet.
  This way does not scale: the proofs are per image and largely by
  hand. A spike in the other direction has begun
  (`experiments/machine-code/lean/MC/Gen/`): code made from the model
  that Aeneas gives of a function, with a proof whose steps are routine,
  and nothing trusted that makes it. Two functions of the core have it:
  one that only computes, whose proof is routine, and one that writes
  the table of tasks, whose proof needed as much work by hand as the
  proof about the compiler's bytes. Nothing writes the programs yet. The
  spike ended there: what is missing is lemmas, made for every type,
  about how it lies in memory.
  Taken up again on 2026-12-09 with another question, after a survey: can
  the proof be found again at every build, by a search that nobody has to
  believe, from what the compiler writes down for a debugger? A first
  count on the kernel's entry (`tools/hints.py`): the debug information
  ties every loop of the core to its loop of the source, one to one, and
  gives the layout of the data as the hand-written proofs have it; it
  places 36 of the 79 variables that the 19 loops need, and all of them
  for one loop. What is left to search for is small (`tools/carried.py`):
  in 13 of the 14 loops with a counter or a result to place, 2 to 20 ways
  to give each a register that the loop carries, 90 in all. For loops of
  the core a tool tries every way and Lean keeps the one that proves
  (`tools/find.py`, `lean/MC/Find/`): the machine's loop against the loop
  that Aeneas made of the source, by one theorem proven once and one proof
  script for all. The tool writes the description of a loop itself, from
  the model, the instructions and the debug information, the layout of a
  task's state included. Fifteen loops of the source are found in each of
  two kernels, where the compiler put them at other places, in other
  registers and some in another form, and four more in one of the two:
  487 ways, thirty-four proven, 451 refused. A theorem
  also says that memory is as it was and which registers were written;
  for the loop that stores, that the table in memory is the model's
  result and that memory outside it is as it was. A third tool
  (`tools/enter.py`) joins the straight code before each loop to its
  theorem: all 34 then begin before the registers are set and are about
  the model's function, the one that the proofs of the core are about;
  32 wrong statements are refused. Each is joined with the core's
  specification of that function (one lemma for all): the machine
  arrives with a value of which the specification holds, with no
  condition on the model left. A fourth tool (`tools/chain.py`)
  connects stretches along a function of the model that calls several:
  for `idle::rest` without a time to wake for, three stretches and the
  branches and stores between them, in both kernels, where the compiler
  kept the two results the other way round (one in a register, one in
  the stack); the theorem is joined with `rest_spec`. The arm with a time to
  wake for is found too: `timer::span` is taken by its specification,
  the checked subtraction behind the last loop by what it returns, and
  the machine's arithmetic on two words, which is not in the model's
  order, is shown to give both. A stretch that stores is joined with
  what reads its table: `wake_expired`, `pick_next` and `next_deadline`
  in the middle of `kernel::decide`, in the kernel of `check`, with
  nothing assumed of the two later stretches; for that the storing
  loop's theorem now states every field of an entry, in both kernels.
  The kernel of `ipc` calls a function between those stretches
  (`sched::most_urgent`, left as a function by the compiler). That
  function is proven from its first instruction to its return against
  the model's function, and each of its four calls in the entry in the
  form of a stretch (`tools/call.py`); its loop reads the table a second
  time at the entry that a value names, which the template now covers.
  The call between the stretches is joined with them, so that chain is
  proven in both kernels: the table of five entries in `ipc` is
  followed entry by entry, each reader sees an entry from its own field
  (the distance is computed from the loops' files), and every stretch
  now says what the code before its loop leaves in registers that the
  loop keeps. The template covers a loop
  that moves a register through a table, one that counts in a register
  and one unrolled for two entries; values of one, two and three
  registers, two values at once, a record of which the code keeps some
  fields, a value that the code does not keep; a second read of the
  table at a place that the value names, a second table, and a loop
  inside a loop, proven with the theorem that the tool found for the
  inner one. Every loop of the core in both kernels is proven. In a
  third kernel (`selftest`) the compiler left `idle::rest` as a
  function with a frame of its own; its five loops, over tables whose
  length is a register, and the code before each are found by the same
  tools. A fifth tool (`tools/whole.py`) proves that function whole, from
  its first instruction to its return, in both arms: the arguments where
  the debug information puts them (a value of two words partly in the
  caller's stack), the result in memory where the caller says, the frame
  and the saved registers, and both cases of every table that may be
  empty. Then a function of the core that calls another: the run-time
  check of the kernel's state (`kernel::consistent`, ADR 0010), whose
  last step asks for the most urgent task. The callee is proven from its
  own first instruction, and its theorem is used at the call; the whole
  check is proven in both arms and joined with its specification: the
  machine answers yes exactly when the state is consistent. In the
  kernels of real systems the compiler put this check into the kernel's
  entry; the same tool proves that copy too, in two kernels, from its
  first stretch to where the entry goes on: into the rest of the entry
  exactly when the state is consistent, to the halt otherwise. A further
  tool joins that with the code before it, which reads the check's
  arguments from the two copies in which the kernel keeps them: from the
  first read on, the entry goes on exactly when both values are intact
  and the state is consistent, and halts the system otherwise. The
  proofs written by hand for functions of the first kernel are moved by
  a tool to the same functions in the second, where they lie elsewhere;
  Lean checks them against the bytes there, and with them the loop tool
  reaches 24 of the second kernel's 27 loops. The code after the check is
  next: in both kernels a tool proves the stretch from where the entry
  goes on, through the moving of the task table and the periodic check
  of the images and the saved registers, to where that check ends or
  the board halts, joined with the theorem before in both kernels. For
  the first kernel the check's theorem had to name the two words of the
  stack that the code stores, not the stretch between them, which holds
  what the code after it reads. A further tool goes on in both kernels to
  where the entry has saved the registers of the task that ran and the
  core has said whether its stack pointer is inside its stack: the
  machine goes where the core's answer says, joined with its
  specification, and the theorem names what the code may have written;
  a further tool joins it with the theorems before, so that it holds
  from the first read of the check's arguments on.
  Paused on 2026-12-13: each further step needed a tool of its own for
  one more stretch of the one entry, and the largest part is still open.
  The experiment is kept, with its checks, as a record and for a paper
  (ADR 0031 says why and what would be needed to go on).
- Ready for a qualified compiler (ADR 0033, 2026-12-13): no certificate is
  bought, but `cargo xtask qualifiable`, new in `ci`, builds every Arm
  program with the Rust of the newest Ferrocene (1.97.0), with a planted
  fault in `deep`. What the Arm programs use of `core` was compared with
  Ferrocene's certified subset: 23 of about 460 kinds were outside it.
  They are rewritten as plain loops and calls, and the compiler's
  division of 64-bit numbers is gone as well; `cargo xtask certified`,
  new in `ci`, keeps it so against the list of the same Ferrocene release,
  from its release branch. (The first comparison used the development
  branch's list, which also has `black_box`; three test tasks now do
  without it.) Ferrocene qualifies no 32-bit RISC-V target; the work is
  for Cortex-M from here.

## The phase with real hardware (begun)

The board is a NUCLEO-U575ZI-Q (STM32U575, Cortex-M33), reached through
its debug probe with probe-rs (ADR 0032).

- Done: the device is a fourth board for the same scenarios. `cargo xtask
  board` writes a system to its flash, runs it from the first stage and
  compares the output with the emulators'. Thirteen of fifteen scenarios
  print the same lines, with the same times and the same number of kernel
  entries, on the real memory protection unit; the compiled core agrees
  with its model on the chip. The processor runs at 160 MHz with its
  instruction cache on, and the kernel's clock counts the chip's
  oscillator of 32 kHz.
- Done: a driver task for the chip's UART. Its interrupt comes through
  the real interrupt controller, and what it sends is heard on the serial
  port of the debug probe and compared apart from what is printed. The
  scenario `irq` got shorter lines, ten milliseconds apart, so that its
  times are the same on a machine whose bytes take time.
- Done (ADR 0034, 2026-12-13): the chip's independent watchdog, a device
  that a task is given and feeds while another task shows signs of life.
  Fed too late or too early, it resets the chip. Two scenarios of the
  device alone show each; `cargo xtask board` reads from the chip that the
  watchdog caused the reset there, and in no other scenario. Fifteen
  scenarios run on the device.
- Done (ADR 0035, 2026-12-13): a real sensor, an SHT45 for temperature
  and humidity, on the chip's I2C bus. The board sets the bus up; a task
  that is given it reads and writes bytes through a library that never
  waits without end, and keeps a measurement only if its checksums are
  right and its temperature is one at which the sensor works. A scenario
  of the device alone reads the serial number and measures five times;
  with the checksum's start value wrong it fails. Sixteen scenarios ran
  on the device.
- Done (ADR 0036, 2026-12-13): time across Stop. The kernel's clock is
  the chip's real-time clock in binary mode, 32 bits on the crystal of
  32 768 Hz, whose alarm wakes the chip; it no longer shares an
  oscillator with the watchdog. When the kernel lets it, the chip waits
  with the flash powered down, or goes into Stop and gets its 160 MHz
  back on waking. `cargo xtask board` reads from the chip whether it was
  in Stop: exactly in the scenarios that print a sleep at depth 2. The
  exact crystal showed that the first line of `irq` took more than a
  millisecond on the device; it is two bytes now, on every board. It also
  showed that one check of all images takes 5.3 ms on the device, more
  than the 4 ms at which the scenario `check` asks for one: that scenario
  no longer runs on the device, and fifteen do.
- Done (ADR 0037, 2026-12-13): words that outlive a reset and a loss of
  power. The first stage keeps its two words as a log of records in two
  pages, each with a number and a checksum, on every board; a test cuts
  the power in every write and erase of a long series, and the next start
  reads the old words or the new. On the device a flash driver writes the
  records, and the words that a system leaves are in the chip's backup
  registers. So the device remembers the oldest version that may start.
  No task writes flash: on the device the flash controller erases any
  page it is told to, so a system now asks, and at the next start the
  first stage writes the list of the received system. The scenario
  `update`, six starts in one run, runs on the device; sixteen do.
- Done (ADR 0037, 2026-12-14): what a loss of power leaves half written
  may be a place that the flash cannot read. The first stage stopped
  there, at every start; now it goes on, and the checksum or the
  signature decides. `cargo xtask board cut` cuts off a real write and
  starts the first stage on what is left.
- Done (ADR 0038, 2026-12-14): a failure that the hardware reports by an
  NMI halts the system with a reason of its own, whatever runs. It used to
  stop the task that happened to run, or hang the kernel. Injected on the
  emulated Arm boards, tried on the device with a place that its flash
  cannot read.
- Done (ADR 0037, 2026-12-14): the first stage writes every record twice,
  and writes both again if a start does not find them whole. A record
  whose writing was cut off could otherwise be read at one start and not
  at the next, and an older one would count again. Such a record was not
  seen on the device; the test on the development machine has them.
- Done (ADR 0032, 2026-12-14): on the device an interrupt finds its task
  waiting, while the processor sleeps and while another task computes. The
  scenario `timer` uses one of the chip's timers for it, as a device for a
  task; seventeen scenarios run there.
- Done (ADR 0036, 2026-12-14): Stop 2 in place of Stop 1. A trial without
  the debug probe showed that the chip really stops its clocks and wakes
  in time, which no run with the probe can show. It also showed that the
  board had told the chip to keep its clocks on for the probe, which would
  have kept every device out of Stop 2; the board no longer does.
  `cargo xtask board alone` repeats the sleep without the probe, with the
  board's code and no kernel.
- Done (ADR 0026, 2026-12-14): the kernel checks the images a part at a
  time while the system runs, and the description says how many bytes. One
  check of 2048 bytes keeps everything else waiting for 0.9 ms on the
  device, where the image of the kernel in one go took 5.7 ms. So the scenario `check`
  runs there too: eighteen scenarios do, all there are.
- Done (ADR 0039, 2026-12-14): one clock against the other. A task can
  have a counter of the watchdog's oscillator and compare it with the
  kernel's clock; if the two do not agree, the system goes to its safe
  state. Tried on the device with either clock failing for real. The
  scenario `clocks` runs there alone, the nineteenth.
- Done (ADR 0040, 2026-12-14): the first stage works while the chip
  protects it against writing. `cargo xtask board guarded` sets the
  protection, sees an erase refused, runs an update and takes the
  protection back. A product sets it; here it stays off.
- Done (ADR 0041, 2026-12-14): a system runs while the chip starts its
  watchdog at every reset, so that what hangs before the first feeding is
  ended too. The first stage runs at 160 MHz for it: every system on the
  device starts four to seven seconds sooner. `cargo xtask board watched`
  sets the option byte, shows it and puts it back. A product sets it.
- Done (ADR 0042, 2026-12-14): a task is told when the supply falls, and
  its system goes to its safe state. Tried with the chip's own monitor; the
  supply itself was not lowered. The scenario `supply` runs on the device
  alone, the twentieth.
- Done (ADR 0043, 2026-12-14): every kernel entry reads the protection unit
  back, with the regions that no task uses, and halts if it has changed.
- Done (ADR 0044, 2026-12-15): on Cortex-M every kernel entry compares the
  settings that never change with what they were at the start: priorities,
  clocks, the supply monitor, pins.
- Done (ADR 0045, 2026-12-15): all memory of a system on the device is in
  RAM that the chip checks once an option bit says so. The first stage
  clears it at every start; one wrong bit in a word is corrected, two halt
  the system. `cargo xtask board corrected` sets the bit, plants wrong bits
  and puts the bit back. A product sets it; here it stays off. Kernel
  entries take some 12 % longer with it.
- Open: measured currents,
  protection of the words that the first stage keeps and
  of secrets.
  The run on the device is done by hand.

## Paused (2026-12-15)

Everything that can be done with what is on the desk is done. Each open item
waits for something from outside:

| Open | Waits for |
|---|---|
| Driver interfaces (Phase 7) | a second driver, to show what two drivers share |
| A bus shared by several sensors (Phase 7) | more sensors on the board |
| The true random number generator | something in the system that needs random numbers |
| Current in each sleep state (Phase 4) | an instrument for current |
| A mapping to the clauses of IEC 61508-3 and IEC 62443-4-2 (Phase 8) | the texts of the standards |
| A review by someone independent (Phase 8) | a reviewer outside the project |
| Proving the machine code itself (Phase 9, step 3) | a new idea; paused on 2026-12-13 |
| The Cortex-M4 and RISC-V ports on real hardware | boards for them |

The paper about the work so far, with the logs of the runs it quotes, is
in `publication/` (2026-12-15).
The repository is public again since 2026-12-15, and the hosted checks run
again, each to its end.
