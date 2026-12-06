# Hazard analysis

## TL;DR

The ways the RTOS itself could make a sensor fail dangerously, each with its mitigation and the requirements behind it. Scheduling, timing, kernel robustness, context switching, fault containment and the isolation of tasks by memory protection are covered by proof or test; time budgets are scheduled for a later phase. Faults of the hardware cannot be prevented by software, so for those the list says how each is detected and what happens then.

## ELI5

A list of worries: what if the wrong job runs, what if we oversleep, what if one job breaks another? Next to each worry is what we do about it. Some are already taken care of, and the rest say when they will be. A second list is about the chip itself going wrong, which we cannot stop but can notice.

## Hazards

Status: initial, kernel-level. Updated in the same change as any feature that
affects it.

These are the ways the RTOS can contribute to a sensor failing dangerously.
Product-level hazards (what a wrong measurement causes in the plant) belong
to the product.

| ID | Hazard | Cause in the RTOS | Mitigation | Requirements |
|---|---|---|---|---|
| HAZ-01 | The kernel stops or behaves arbitrarily | Panic, overflow, out-of-bounds access or endless loop in kernel code | Core proven free of runtime errors | REQ-KRN-001 |
| HAZ-02 | A safety-relevant task does not run when it should | Scheduler selects the wrong task, or a kernel entry skips a step | Scheduler and kernel step proven against their specifications | REQ-SCHED-001, REQ-SCHED-002, REQ-KRN-002 |
| HAZ-03 | The device sleeps through a deadline | Wake-up time computed too late, a due task not woken, or the timer set later than decided | Wake-up time and wake-up set proven; timer arithmetic model-checked | REQ-TIME-001, REQ-TIME-002, REQ-CLK-001 |
| HAZ-04 | One task corrupts another task or the kernel | Protection region wider than intended, writable code, or a configuration that gives a task memory it must not have | While a task runs, the protection unit holds the regions of that task and no others, written again at every resume; an access outside them stops the task at that instruction, on all three architectures. Region registers model-checked to be exact and never writable and executable, for each of the three protection units. The configuration validator, proven, accepts a region table only if no task reaches the kernel's memory or another task's, except memory both declare shared, which a less critical task cannot write; every stack is private. Each task is linked on its own and reaches no code but its own (ADR 0014). The kernel keeps a task's registers in its own memory and stops a task whose stack pointer has left its stack | REQ-MPU-001, REQ-MPU-002, REQ-MPU-003, REQ-MPU-004, REQ-MPU-005, REQ-CFG-001, REQ-CFG-002, REQ-CTX-001, REQ-CTX-002, REQ-TSK-001 |
| HAZ-05 | A faulty task keeps the processor | No limit on execution time | The validator rejects a configuration in which a less critical task is more urgent than a more critical one, so a faulty task can delay only tasks that are no more critical than itself. Phase 5: per-task time budgets, watchdog | REQ-CFG-003 |
| HAZ-06 | A fault goes unnoticed, or a faulty task keeps running | Fault not detected, not attributed to the right task, or the task resumed afterwards | A task that misbehaves is stopped at once and only it; proven that a faulted task never runs again. Phase 3: report to a supervisor task with a declared restart or safe-state policy | REQ-FLT-001, REQ-FLT-002 |
| HAZ-07 | The running system differs from the reviewed configuration, or the reviewed configuration is unsafe | Error in the configuration or in its generator; tables altered between build and boot | The tables are generated from the description of the system, and the linker gets the memory of the kernel and of each task from the same layout. The validator, part of the proven core, accepts exactly the configurations that keep tasks apart; the kernel runs it again at boot and starts no task if it refuses. The generator explains a refusal but cannot overrule it | REQ-CFG-001, REQ-CFG-002, REQ-CFG-003, REQ-CFG-004, REQ-CFG-005, REQ-CFG-007 |
| HAZ-09 | A task continues with wrong register contents, or the wrong task continues, or a task starts with variables that were not set up | Error in trap entry, trap exit, context switch or the start-up code of a task | Shell kept minimal and free of decisions; reference scenario with a preempted computing task and a task that depends on its variables, identical on three architectures; shown to fail when a register is mishandled or a first value is not copied | REQ-SHL-001, REQ-PORT-001, REQ-TSK-002 |
| HAZ-18 | A task waits for another task and never continues | Tasks wait for each other in a circle, a critical task waits for a less critical one that is faulty, or a task waits for one that has been stopped | Who may send to whom is part of the configuration. The validator, proven, accepts a channel only to a more urgent task, and proven from this and REQ-CFG-003: never to a less critical one (ADR 0015). The kernel stops a task that sends without a channel, and checks at every entry that each waiting task has a channel to the task it waits for; proven that an entry keeps this, so every task waits for a more urgent one and nobody waits in a circle. Proven that a fault of a task lets every task continue that waits for it, and that a message to a stopped task fails at once. Not covered yet: a server that neither answers nor faults (time budgets and watchdog, Phase 5) | REQ-CFG-007, REQ-IPC-001, REQ-IPC-003, REQ-IPC-004 |
| HAZ-19 | A task acts on a message that was not meant for it, comes from another task than it believes, or is not what was sent | Error in deciding which message goes where, or in handing it over | Proven and model-checked: a message is handed over only along a channel, to the task it was sent to, once, and an answer only to the task that waits for it. The shell copies the four words between registers that it keeps in its own memory and names the sender to the receiver; tested on the development machine against the reference model with random sequences, and in the scenario `ipc` on three architectures, with seeded faults in the code that only runs on a board | REQ-IPC-001, REQ-IPC-002, REQ-IPC-005 |
| HAZ-10 | The kernel itself faults and continues in an undefined state | Fault or unexpected trap while the kernel runs | The trap handler stops on a trap taken inside the kernel; a fault outside any task and the loss of all tasks are reported to the board (`Board::halt`), where a product enters its safe state. The safe state itself is Phase 5 | REQ-SHL-001 |

## Hazards from the hardware

The hardware fails at random, whatever the software does. DeRTOS cannot
prevent these faults; it detects them and reacts, by stopping the affected
task or by entering the safe state (ADR 0010). What each mechanism detects
on a given chip, and how often it must run, is part of the product's
analysis.

| ID | Hazard | Cause in the hardware | Detection and reaction | Requirements |
|---|---|---|---|---|
| HAZ-08 | Memory content changes spontaneously | Bit flip in RAM, from radiation, wear or a marginal supply | Kernel state: at every entry the kernel checks that its state is one that an entry can have left, and halts if it is not. The check is proven to raise no false alarm; it notices up to three changed bits in the state of a task, any change to the task that runs, and a sleeper whose time lies before the last entry. The rest (a changed wake-up time, saved registers) needs the second copy of Phase 5. Task memory: tests at start-up and in the background, and memory-error traps treated as faults where the chip has them (Phase 5). Stacks: an overflow is caught by memory protection and by the kernel's check of the stack pointer | REQ-KRN-003, REQ-MPU-005, REQ-CTX-002 |
| HAZ-11 | The program changes | Flash cell decays or is disturbed | Phase 5: checksum of the image at start-up and in the background; shares its code with secure boot (Phase 6) | not yet written |
| HAZ-12 | The processor hangs or executes something else than the program | Fault inside the core, or a disturbance | An unexpected trap already stops the task or the kernel (REQ-FLT-002, REQ-SHL-001). Phase 5: windowed watchdog on an independent clock, fed only when every critical task has met its deadline. A single core cannot fully check itself: coverage is partial | REQ-FLT-002, REQ-SHL-001 |
| HAZ-13 | Time passes faster or slower than the kernel believes, or stops | Oscillator fails or drifts | Phase 5: cross-check of two independent time sources; the watchdog's own clock covers a stop. Needs a real board (Phase 4) | not yet written |
| HAZ-14 | Memory protection or another setting silently changes | Bit flip in a configuration register | Protection registers are written again every time a task is resumed, so an altered one is put right at the next kernel entry; a region that changed in between can at worst stop a task or let it reach memory until then. Read-back of these and of the other settings in the background (Phase 5) | REQ-MPU-005; the rest not yet written |
| HAZ-15 | The processor runs outside its voltage range | Supply dips or fails | Phase 5: supply monitor interrupt leads to the safe state. Needs a real board (Phase 4) | not yet written |
| HAZ-16 | A wrong measurement is taken for a right one | Sensor element or peripheral fails | Driver tasks check plausibility and use redundancy (Phase 7). The kernel supervises their deadlines and reports their faults to the supervisor (Phase 3) | not yet written |
| HAZ-17 | A hardware fault is detected too late to matter | A diagnostic runs too rarely, for example to save energy | Phase 5: the interval of every diagnostic is configuration, and the validator checks it against the reaction time the product declares | not yet written |
