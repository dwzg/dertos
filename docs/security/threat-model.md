# Threat model

Status: initial. Updated in the same change as any feature that affects it.

## TL;DR

What an attacker on the network, inside a compromised task or in the supply chain could try, and what stops them. The largest open items are that tasks are not yet isolated from each other (THR-01, THR-10); both are closed in Phase 2.

## ELI5

Imagine a burglar: where could they get in, and what would they want? We write down every door and window, and say which already have a lock and which get one next.

## What is protected

| Asset | Property |
|---|---|
| Measurement and its transmission | Integrity, availability |
| Firmware and configuration | Integrity, authenticity |
| Keys and device identity | Confidentiality, integrity |
| Kernel and other tasks' memory | Integrity, confidentiality |

## Who attacks, and from where

| Attacker | Capability |
|---|---|
| Remote, on the fieldbus or network | Sends arbitrary messages to any exposed protocol task |
| Compromised task | Runs arbitrary unprivileged code inside one task after exploiting it |
| Supply chain | Tampers with a dependency or a tool |
| Local, with physical access | Uses debug ports, replaces firmware; fault injection is covered only in part (THR-12); side channels are out of scope for now |

## Trust boundaries

1. Between each task and the kernel: the system call interface.
2. Between tasks: IPC.
3. Between the device and the outside: protocol tasks.
4. Between the build environment and the device: firmware images.

## Threats and mitigations

| ID | Threat | Mitigation | Status |
|---|---|---|---|
| THR-01 | A compromised task reads or writes memory it does not own | Memory protection per task, regions exact and disjoint | **Open.** Tasks run unprivileged, but memory protection is not switched on yet: every task can still reach all memory. Region encoding model-checked (REQ-MPU-001); enforcement and isolation proof in Phase 2. The configuration validator is proven to accept only region tables that keep tasks out of each other's memory and out of the kernel's (REQ-CFG-001, REQ-CFG-002) |
| THR-02 | A compromised task crashes or confuses the kernel through system call arguments | Every argument validated by proven core code; core free of runtime errors | Done for the one system call that exists: any number and argument is handled, an unknown call stops the caller (REQ-SYS-001, REQ-KRN-001, REQ-KRN-002) |
| THR-03 | A compromised task runs injected code | No region is both writable and executable; the encoding API cannot express one | Done for ARMv8-M (REQ-MPU-002); ARMv7-M and RISC-V follow with their memory protection in Phase 2 |
| THR-04 | A compromised task starves others | Fixed priorities, and no task more urgent than a more critical one (REQ-CFG-003); later per-task time budgets | Partly done; budgets in Phase 5 |
| THR-05 | A task talks to a task it has no business with | IPC partners declared statically and checked by the kernel | Phase 3 |
| THR-06 | Modified or downgraded firmware is installed | Secure boot, signed updates, rollback protection | Phase 6 |
| THR-07 | Keys are extracted by a compromised task | Keys held by a dedicated task; later TrustZone | Phase 6 |
| THR-08 | A malicious or vulnerable dependency enters the build | Core has no dependencies; the device image has none from outside this repository; tools and test libraries are few, pinned by the lock file, restricted to open-source licences and checked against the advisory database | `cargo xtask deny` |
| THR-09 | A tool miscompiles or mistranslates | Pinned versions; trusted base documented; the compiled core is compared with a reference model on each of three architectures | REQ-PORT-001; see `docs/verification/trusted-base.md` |
| THR-10 | A compromised task sets its stack pointer to memory it does not own and traps, so that the kernel writes the task's registers there, or reads system call arguments from there | The kernel keeps a task's registers in its own memory, and checks the stack pointer against the task's stack region before it reads anything from the stack (ADR 0012) | Done for the kernel's own accesses: REQ-CTX-001, REQ-CTX-002; a task that traps with a stray stack pointer is stopped. **Open on Cortex-M** until memory protection is on (Phase 2, with THR-01): the processor itself still writes eight registers where the stack pointer points before the kernel stops the task |
| THR-11 | A compromised task switches off or reprograms the kernel's timer, or uses an instruction reserved for the kernel | Tasks run unprivileged; the processor refuses the operation and the kernel stops the task | Done for the timer and for kernel-only instructions, tested on three architectures (REQ-FLT-002). Other devices need memory protection: Phase 2 |
| THR-12 | An attacker with physical access disturbs the supply or the clock so that the processor skips a check or corrupts kernel state | Not a design goal of its own yet. The detection of hardware faults (ADR 0010) covers part of it: kernel state is checked against its proven invariant at every kernel entry, protection registers are written again at every task switch, and a violation ends in the safe state | Phase 2 (partial) |
