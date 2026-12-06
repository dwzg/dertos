# Hazard analysis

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
| HAZ-04 | One task corrupts another task or the kernel | Protection region wider than intended | Region registers model-checked to be exact; full isolation proof in Phase 2 | REQ-MPU-001 |
| HAZ-05 | A faulty task keeps the processor | No limit on execution time | Phase 5: per-task time budgets, watchdog | not yet written |
| HAZ-06 | A fault goes unnoticed | Fault not reported, or no defined reaction | Phase 3: supervisor task with declared restart or safe-state policy | not yet written |
| HAZ-07 | The running system differs from the reviewed configuration | Error in the configuration generator | Phase 2: configuration validator in the core, proven, run again at boot. Until then the task table is written by hand in the board | not yet written |
| HAZ-08 | Memory content changes spontaneously | Random hardware fault | Phase 5: memory self-tests, stack guards | not yet written |
| HAZ-09 | A task continues with wrong register contents, or the wrong task continues | Error in trap entry, trap exit or context switch | Shell kept minimal and free of decisions; reference scenario with a preempted computing task, identical on three architectures; shown to fail when a register is mishandled | REQ-SHL-001, REQ-PORT-001 |
| HAZ-10 | The kernel itself faults and continues in an undefined state | Fault or unexpected trap while the kernel runs | The trap handler stops on a trap taken inside the kernel; a fault outside any task and the loss of all tasks are reported to the board (`Board::halt`), where a product enters its safe state. The safe state itself is Phase 5 | REQ-SHL-001 |
