# ADR 0014: A task is a program of its own

Date: 2026-12-06. Status: accepted.

## TL;DR

Each task is built and linked on its own, into a piece of flash and a piece of RAM that the description of the system gives it. The kernel is linked into what the tasks leave. A task can then read and execute its own code and nothing else in the flash: not the kernel, not another task. The kernel starts a task at the first address of its code. Tasks are written without unsafe code, and a check enforces it; the few exceptions are listed by file with a reason.

## ELI5

Until now all jobs and the referee shared one big instruction book, and everyone could read all of it. Now every job has its own booklet in its own locked drawer, and the referee has his. A job can read only its own booklet. And the jobs are written in a way that does not even let them try to pick a lock; the few that must try, to test the locks, are on a list.

## Context

ADR 0013 switched memory protection on, but all tasks and the kernel were
one linked image, so every task was given the whole flash to read and
execute. Anything in flash was readable by every task, which rules out
keeping anything there that one task must not see, and a compromised task
could run any code of the kernel or of another task with its own rights.
Tasks were functions of the kernel image and could contain any code.

## Decision

1. **One program per task.** A task is a binary of its own, linked with
   the script `task.x` of `dertos-user`. `system.toml` says how much flash
   its code gets (`code`) and how much RAM its variables get (`data`, left
   out for a task without variables), next to the size of its stack. Each
   is a region: a power of two in size, at a multiple of its size
   (ADR 0011).
2. **The generator lays out flash as it lays out RAM.** The parts of the
   tasks are taken from the top of each; the kernel is linked into what is
   left. The kernel's flash is a region of the table, like its RAM, so
   that the proven validator refuses a table in which a task's code meets
   the kernel's flash or another task's. The generator hands each program
   the memory to link into, which is exactly its regions.
3. **Sizes are declared, not measured.** A task that outgrows what its
   system describes does not link. There is no second build pass that
   measures tasks and then lays them out.
4. **A task starts at the first address of its code.** The kernel takes
   that address from the validated region table: the region that the task
   may execute (REQ-TSK-001). There is no separate table of entry points
   that could disagree with the regions. A task without such a region does
   not start, and the system halts at boot.
5. **Start-up code belongs to the task.** `task.x` puts the start-up code
   of `dertos-user` at that address. It sets up the task's variables
   (REQ-TSK-002) and jumps to the function that the task names with
   `dertos_user::task!`. It runs unprivileged, in the task's own memory:
   a mistake in it harms that task only. A task that returns from its
   function arrives at the return address that the kernel started it with,
   which faults. A task that panics stops.
6. **The programs stay separate files.** A system is a kernel image and
   one image per task. The emulator loads them together. Putting them into
   one file for a device is packaging, and comes with the first real
   board. (ADR 0029 signs a list of the separate images; it packages
   nothing.)
7. **Tasks contain no unsafe code.** Every task, and every library that a
   task links, forbids unsafe code (`#![forbid(unsafe_code)]`).
   `cargo xtask tasks` fails if one does not. The compiler does not object
   when such a crate uses a macro of another crate that expands to unsafe
   code, so the check also refuses the word `unsafe` anywhere in those
   sources outside comments. What needs unsafe code is listed in
   `xtask/src/tasks.rs` by file, with the reason: the system call and the
   start-up code in `dertos-user`, and the test tasks whose purpose is to
   do what is forbidden. A crate from outside the repository is refused
   until it is listed.
8. **The proven core does not change.** Regions, the validator and its
   proof are as they were; only the tables that the generator writes are
   different.

## Consequences

- A task that reads flash outside its own code is stopped at that
  instruction, on all three architectures (task `snoops` of the scenario
  `isolation`). The kernel's code and constants, and those of other
  tasks, are out of reach. The open point of ADR 0013 and of threat THR-01
  is closed. A place for secrets that no task can read is then a matter of
  not giving that flash to any task (with the first key that a task
  holds, Phase 7).
- Tasks share no code. Each carries its own copy of the library code it
  uses; the tasks of the scenarios take between 60 and 500 bytes each.
- Flash is given out in powers of two, so up to half of what a task gets
  can lie unused.
- A task has three regions: stack, code and, if it has variables, data.
  One of the four slots of ADR 0013 is left, for a device.
- Changing a task rebuilds that task; the kernel image changes only when
  the layout does.
- The rule about unsafe code is a second barrier, not the mechanism:
  isolation rests on memory protection, which holds whatever the code of
  a task is. The rule is a property of the source that the kernel cannot
  verify, and it has limits: code that a build script generates is covered
  only by the compiler's lint, and a listed file is reviewed, not checked.
- What the tests cannot show: the emulator's memory is zero when a system
  starts, so start-up code that failed to zero variables would not be
  noticed at its first start. Copying first values is tested, with a
  seeded fault. Zeroing is tested since tasks can be restarted
  (ADR 0018): a restarted task finds a variable zero that it had
  changed, also with a seeded fault.
- QEMU emulates RISC-V slowly where a region is smaller than a page of
  4096 bytes, so the code of each task in the scenarios is given one page.
