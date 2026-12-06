# ADR 0003: Static microkernel

Date: 2026-12-06. Status: accepted.

## Context

Candidates were: a static microkernel (everything declared at build time), a
dynamic capability kernel in the style of seL4, and a single address space
without isolation.

## Decision

DeRTOS is a static microkernel.

- The set of tasks, their priorities, memory regions, interrupt ownership and
  permitted IPC partners are declared in a system description and compiled
  into static tables. Nothing is created or destroyed at run time. There is
  no heap in the kernel.
- Tasks, including drivers, run unprivileged and are isolated from each
  other by the memory protection unit.
- Scheduling is fixed-priority preemptive and tickless. Priority 0 is the
  most urgent.
- IPC is synchronous send/receive/reply, with the kernel copying directly
  between the two tasks, plus notification bits for interrupts and timers.
- A task may send only to a task of strictly more urgent priority. The
  resulting call graph is acyclic, which rules out deadlock and unbounded
  priority inversion by construction.
- A faulting task is stopped and reported to a supervisor task, which applies
  the declared restart or safe-state policy.

## Why

An industrial sensor has a fixed function, so run-time flexibility buys
nothing and costs proof effort, memory and energy. A static system has a
small state space, bounded resource use that can be checked before
deployment, and behaviour an assessor can review from one configuration
file. Isolation is kept because a compromised or faulty driver must not be
able to take the whole device with it.
