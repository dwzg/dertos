# ADR 0017: A device belongs to one task, and its interrupt is a notification

Date: 2026-12-07. Status: accepted and built.

## TL;DR

A driver is an ordinary task. The description of a system gives it a device of the machine by name: the registers of the device become a region that only this task can reach, and the interrupt line of the device becomes an entry in a fifth table of the static configuration. When the device raises its line, the kernel sets the notifications of that entry for the task (ADR 0016) and holds the line back; the task deals with the device and then asks the kernel, with a sixth system call, to let the line through again. A task that asks for a line that is not its own is stopped. The kernel contains no driver and no code that runs on behalf of a device, and a device can cost it only one entry each time its driver asks for one.

## ELI5

Some jobs look after a machine part, say a doorbell. Only that job may touch the doorbell's buttons. When the doorbell rings, the referee does not go to the door himself: he rings the job's own little bell and then covers the doorbell, so it cannot ring again and again. When the job has been to the door, it tells the referee to uncover the doorbell. Nobody else may tell him that.

## Context

A sensor is devices: converters, buses, radios. Their drivers are the
largest and least trusted code of a system, and in a static microkernel
(ADR 0003) they are tasks: isolated like every other task, and written
without unsafe code where possible (ADR 0014).

A driver needs two things that no task had so far: the registers of its
device, and to be told when the device wants attention. The kernel must
give both without learning anything about any device, without running
code for a device in privileged mode, and without a device or its driver
being able to take the processor from more urgent tasks (ADR 0009).

The shell never nests (ADR 0007): on Cortex-M every exception has the same
priority, on RISC-V the kernel runs with interrupts off. So an interrupt
is one more reason to enter the kernel, like a system call or the timer.

## Decision

1. **A machine names its devices.** A board's build script gives the
   generator a list: for each device a name, where its registers lie, and
   its interrupt line if it has one. Nothing outside this list, the flash
   and the RAM can become memory of a task.
2. **A task is given a device by name.** In `system.toml`:
   `devices = [{ device = "uart", bits = 0b1 }]`. The registers become a
   region of the task, readable and writable, like its stack: the same
   table, the same validator, the same memory protection (ADR 0013). A
   device belongs to at most one task (REQ-CFG-008).
3. **A fifth table: interrupts.** `interrupts: &[Interrupt]`, where an
   entry names the line, the task that it belongs to and the notifications
   that it sets. The generator makes at most one entry for a line; the
   core takes the first if there were several, and the validator has
   nothing to check: an entry for a task that does not exist, or with no
   notification, does nothing.
4. **An interrupt is a notification from nobody.** When a line is raised,
   the core sets the notifications of its entry for its task, exactly as
   if a task with a signal had set them (ADR 0016): at once if the task
   waits for a message, kept otherwise, dropped if the task has been
   stopped. No other task changes, and the scheduler decides who runs: a
   driver that is more urgent than the task that was interrupted runs
   next, one that is less urgent when its turn comes (REQ-IRQ-001).
5. **The kernel holds the line back.** Before it passes the interrupt to
   the core, the shell stops the line from causing another trap. A device
   that keeps its line raised, as most do until they are served, would
   otherwise trap again at once and for ever. The shell never touches the
   device: only the driver knows how to make it take the interrupt back.
6. **The task has it let through again.** A sixth system call names a
   line. If the line belongs to the caller, the core's decision tells the
   shell to let it through; otherwise the caller is stopped, as for a
   message without a channel (REQ-IRQ-002). The driver calls it after it
   has dealt with the device.
7. **The core decides, the shell carries.** The third part of the core's
   decision is now "what else to do": nothing, hand over a message, hand
   over notifications, or let a line through. Holding back and letting
   through are two functions of a board, next to its clock. On Cortex-M
   they disable and enable the line in the interrupt controller, where
   every line of a device has the same handler; on RISC-V they are the
   claim and the completion of the platform-level interrupt controller
   (REQ-IRQ-004).
8. **At boot every line of the table is let through**, and no other is
   ever: a line without an entry that traps nevertheless is held back for
   good (REQ-IRQ-003).
9. **An interrupt does not excuse a stray stack pointer.** If the task
   that an interrupt finds running has left its stack, the task is stopped
   as at any other entry (ADR 0012), and the interrupt is left alone: its
   line is still raised and traps again at once, now with nothing wrong.
10. **Registers are reached through a library.** Reading and writing a
    register needs unsafe code, which a task does not contain (ADR 0014).
    A library for the device does it behind safe functions and is listed
    as an exception with its reason, as the system call stub is. It is
    safe to call from any task: one that has not been given the device is
    stopped by the kernel at its first access.

## Consequences

- The kernel has no interrupt handlers of devices, no table of handler
  functions, and no device-specific code. An interrupt costs one kernel
  entry, which sets some bits.
- A device cannot flood the processor. However often it raises its line,
  the kernel is entered once and then again only after the driver has
  asked. What a faulty device can take is bounded by what its driver may
  take, which is a matter of the driver's priority and of its time
  budget (ADR 0020).
- A driver learns that its device wants attention, not how often. The
  device says the rest: its status registers are the driver's to read.
- A driver that lets its line through before the device has taken the
  interrupt back is interrupted again at once. That is its own time.
- A driver that never has its line let through again hears nothing more
  from its device. Nothing else is affected; noticing a silent driver is
  the job of the watchdog and the supervisor.
- The time from an interrupt to its driver running is one kernel entry
  plus whatever more urgent tasks need. A device that cannot wait that
  long needs hardware that buffers, not a handler in the kernel.
- Giving a task a device gives it everything the device can do. A device
  that reads or writes memory on its own (DMA) reaches past the memory
  protection of its driver; such a device is a decision for the review of
  the configuration, and its driver is as critical as the memory that it
  can reach.
- On the emulated machines the UART has sent a byte the moment it is
  written, so in the scenario `irq` the interrupt always finds the driver
  running. That an interrupt wakes a waiting task while another task or
  none runs is proven for the core and tested for the shell on the
  development machine. The first device does not show it either: its
  driver waits until the byte is out, so that the scenario runs there as
  in the emulators (ADR 0032). Since 2026-12-14 a scenario of the device
  alone shows both cases with a timer of the chip (`timer`, ADR 0032).
- The vector table of the Cortex-M shell has entries for 96 interrupt
  lines, enough for the boards at hand. A machine with more needs a
  larger number there, and nothing else.
- The kernel has six system calls, and five tables of which the validator
  judges three. (Seven calls since ADR 0018, six tables since ADR 0019.)
- Since ADR 0019 the kernel waits when a driver waits for its device and
  nothing else can run. Until then it stopped the system in that case.
