# Threat model

Status: initial. Updated in the same change as any feature that affects it.

## TL;DR

What an attacker on the network, inside a compromised task or in the supply chain could try, and what stops them. Tasks are isolated from each other and from the kernel by memory protection (THR-01, THR-10). Tasks talk to each other only as the configuration allows (THR-05), a device belongs to one task (THR-11), only its supervisor brings a stopped task back (THR-13), and no task decides how deep the machine sleeps (THR-14). The largest open items are time budgets, secure boot and update, which later phases bring.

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
| THR-01 | A compromised task reads or writes memory it does not own | Memory protection per task, regions exact and disjoint | Done (ADR 0013): while a task runs, the protection unit holds that task's regions and no others (REQ-MPU-005); reading another task's stack, writing kernel memory and overflowing the stack each stop the task, tested on three architectures and with seeded faults. Encodings model-checked exact (REQ-MPU-001, REQ-MPU-003, REQ-MPU-004). The configuration validator is proven to accept only region tables that keep tasks out of each other's memory and out of the kernel's (REQ-CFG-001, REQ-CFG-002). Each task is a program of its own and reaches no flash but its own code (ADR 0014, REQ-TSK-001): reading the kernel's flash stops the task. As a second barrier, tasks contain no unsafe code, enforced by `cargo xtask tasks`, with the exceptions listed by file. **Open:** a region for secrets outside every task's code (Phase 6); the proof covers the tables, and the step from tables to registers is tested and model-checked, not proven |
| THR-02 | A compromised task crashes or confuses the kernel through system call arguments | Every argument validated by proven core code; core free of runtime errors | Done for the seven system calls that exist: any number, any task named, any time, any notifications and any interrupt line are handled; an unknown call, a message without a channel, an answer to a task that does not wait for one, a notification that no signal allows, a request for an interrupt of another task and the restart of a task that the caller does not supervise each stop the caller (REQ-SYS-001, REQ-KRN-001, REQ-KRN-002, REQ-IPC-001, REQ-IPC-002, REQ-NTF-001, REQ-IRQ-002, REQ-SUP-002). A message is four words in registers: the kernel takes no address and no length from a task |
| THR-03 | A compromised task runs injected code | No region is both writable and executable; the encoding API cannot express one. The validator refuses a configuration in which a writable region meets an executable one, within a task or between tasks | Done on three architectures: REQ-MPU-002 (model-checked), REQ-CFG-006 (proven), REQ-MPU-005; executing from the stack stops the task |
| THR-04 | A compromised task starves others | Fixed priorities, and no task more urgent than a more critical one (REQ-CFG-003); later per-task time budgets | Partly done; budgets in Phase 5. A task that has a device cannot use its interrupt to take more: the kernel holds the line back after every interrupt until the task itself has it let through, which costs the task a system call (REQ-IRQ-003) |
| THR-05 | A task talks to a task it has no business with, or pretends to be another task | Who may send to whom, and who may notify whom with what, is declared in the configuration and checked by the kernel; the kernel, not the sender, tells a receiver whom a message is from (ADR 0015, ADR 0016) | Done: the channels are a table that the proven validator checks at build time and at boot (REQ-CFG-007, REQ-CFG-004). Proven that a message is handed over only along a channel and that a task that sends without one is stopped (REQ-IPC-001); tested on three architectures in the scenario `ipc`. A server must still judge what a permitted client asks for: the kernel does not know what the four words mean. Notifications likewise: proven that one is set only as a signal allows and that a task that tries otherwise is stopped (REQ-NTF-001); tested in the scenario `notify`. A notification does not say who set it, so tasks that must be told apart get bits of their own. A task that notifies again and again takes no kernel memory and no time but its own: a bit that is set stays set |
| THR-06 | Modified or downgraded firmware is installed | Secure boot, signed updates, rollback protection | Phase 6 |
| THR-07 | Keys are extracted by a compromised task | Keys held by a dedicated task; later TrustZone | Phase 6 |
| THR-08 | A malicious or vulnerable dependency enters the build | Core has no dependencies; the device image has none from outside this repository; tools and test libraries are few, pinned by the lock file, restricted to open-source licences and checked against the advisory database | `cargo xtask deny` |
| THR-09 | A tool miscompiles or mistranslates | Pinned versions; trusted base documented; the compiled core is compared with a reference model on each of three architectures | REQ-PORT-001; see `docs/verification/trusted-base.md` |
| THR-10 | A compromised task sets its stack pointer to memory it does not own and traps, so that the kernel writes the task's registers there, or reads system call arguments from there | The kernel keeps a task's registers in its own memory, never reads a task's stack (a system call passes its arguments in registers that the kernel has saved), and stops a task whose stack pointer is outside its stack region (ADR 0012). On Cortex-M the processor's own write of eight registers is checked by the protection unit (ADR 0013) | Done: REQ-CTX-001, REQ-CTX-002, REQ-MPU-005; a task that traps with a stray stack pointer is stopped, and nothing is written outside its regions. A system call that faults this way is discarded, not delivered to the next task |
| THR-11 | A compromised task switches off or reprograms the kernel's timer, or uses an instruction reserved for the kernel | Tasks run unprivileged; the processor refuses the operation and the kernel stops the task | Done for the timer and for kernel-only instructions, tested on three architectures (REQ-FLT-002). No task can reach the interrupt controller, or a device that its system does not give it: its regions cover only its stack, its code, its variables and the registers of its own devices, which the machine's description lists and of which each belongs to at most one task (REQ-MPU-005, REQ-CFG-008). A task that writes to the device of another is stopped, as is one that has the interrupt of another let through (REQ-IRQ-002); both tested on three architectures in the scenario `irq`. A task that has a device can do with it whatever the device allows: a device that can reach memory by itself (DMA) must not be given to a task that is not trusted with that memory |
| THR-12 | An attacker with physical access disturbs the supply or the clock so that the processor skips a check or corrupts kernel state | Not a design goal of its own yet. The detection of hardware faults (ADR 0010) covers part of it: kernel state is checked at every kernel entry against what the proofs say an entry leaves, protection registers are written again every time a task resumes, and a violation ends in the safe state | Partly done: REQ-KRN-003, REQ-MPU-005. Watchdog, clock and supply monitoring in Phase 5 |
| THR-14 | A compromised task drains the battery, or makes the machine sleep so deep that another task reacts too late | How deep the machine may sleep while a task waits is part of the configuration and cannot be changed by a task; the kernel chooses the deepest state that every waiting task allows (ADR 0019) | Partly done: proven that the depth is never deeper than a task that waits for a message allows, so no task makes another late through sleep (REQ-SLP-001). A task can keep the machine awake by running, which is THR-04 and waits for time budgets (Phase 5), or by waiting for a message with the depth that the configuration gave it, which is reviewed with the configuration |
| THR-13 | A compromised task brings a stopped task back to life, stops the whole system, or makes a supervisor believe that a task has faulted | What a fault means, and who supervises whom, is declared in the configuration; the kernel lets only the supervisor of a task restart it (ADR 0018) | Done: proven that a faulted task stays as it is unless its own supervisor, which runs, restarts it, and that any other task that asks is stopped (REQ-FLT-001, REQ-SUP-002); tested on three architectures in the scenario `supervisor`. The proven validator accepts a configuration only if a fault means the safe state for no task that another is more critical than, and no supervisor is less critical than its task (REQ-CFG-009), so a compromised less critical task can neither stop the system by faulting nor decide over a more critical task. It can fault as often as it is restarted: how often that is, is the supervisor's decision, and each restart costs the supervisor a system call. **Open:** a task whose fault means the safe state can force it at will, which the configuration grants only to the most critical tasks; and a signal can be declared that sets the same notifications for a supervisor as a fault does, which the generator does not refuse and the review of the configuration has to judge |
