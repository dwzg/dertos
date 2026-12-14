# ADR 0026: The kernel checks itself again while the system runs, and what a halt must do

Date: 2026-12-07. Status: accepted and built. Changed on 2026-12-14: the
images are checked a part at a time (decisions 1, 2, 5 and 8), and the
check runs on the NUCLEO-U575ZI-Q too.

## TL;DR

A system can declare how often the kernel checks itself while it runs, and how many bytes of the images it reads each time. The kernel goes round: part by part it computes the checksum of its own image and of every task's again, as it does in one go before the first task runs, and begins anew after the last. Each time it also compares the two copies of the registers of every task, also of tasks that never run again. A changed image is found within two rounds, unless the change is in its stored length. How many bytes are read at once decides how long nothing else can run: on the real board 0.9 ms for 2048 bytes and 0.16 ms for 256, where the image of the kernel in one go took 5.7 ms. The timer brings the kernel in for a check when nothing else does. Until now a program that changed in flash after the start was found at the next start only, which for a sensor can be years away. Tested by changing bits in the image of a stopped task while the system runs: each of 75, on three machines, halted the system. The same record writes down what a board's `halt` must do, which is where a product enters its safe state.

## ELI5

A night watchman who checks every door when the building opens in the morning has done half the job: a door can break at noon. So he keeps walking his round, also past the rooms that nobody uses any more, and an alarm clock reminds him even when the building is quiet. While he looks at a door nobody can ask him for anything, so he does not walk the whole round at once but looks at a few doors each time. How often he goes and how many doors he looks at is written in his contract, where everybody can read it.

## Context

Two checks were made once, or only on use:

- **The images.** The kernel checks the checksum of every image before
  the first task runs (ADR 0022). A bit of flash that changes later was
  noticed at the next start. A sensor may run for years without one.
- **What the kernel keeps twice** is compared when it is used (ADR 0024).
  That is enough to keep a changed value from being used. It is not
  enough to learn of a memory cell that has failed: the registers of a
  task that waits for a long time, or has stopped, are not looked at.

HAZ-17 asks more generally that a fault is not found too late because a
check runs too rarely, for example to save energy.

## Decision

1. **One entry with two numbers in the description of a system**:
   `check = { every = 100000, bytes = 512 }`, the longest time from one
   check to the next, in microseconds, and the most bytes of an image that
   one check reads. Left out, the system is checked as before.
2. **What is checked is everything that can be checked again**: the
   checksum of every region that can be executed, and the two copies of
   the saved registers of every task. The registers are compared at every
   check, the images a part at a time (decision 8). The rest of what the
   kernel keeps is compared at every entry anyway. A failure halts with
   the reason that the same check gives elsewhere: a bad image, or a
   corrupt state.
3. **A check is made at a kernel entry, in the shell.** The core is not
   changed and knows nothing of it. The first entry at or after the time
   at which a check is due makes it.
4. **The timer is set for the next check as for a task that is due**: no
   later than that time. A system in which every task waits is woken for
   its checks. That is the energy that the checks cost, and the number
   in the description decides it.
5. **Checks keep to a grid.** The next check is due the declared time
   after this one was due, not after it was made. Otherwise each would
   come a little later than the one before, and checks would drift
   against the periods of the tasks. An entry that is later than a whole
   time between two checks starts the grid anew, so that missed checks
   are not made up for one after the other.
6. **No second number to compare with.** The plan was a reaction time
   that the product declares and a validator that compares every
   interval with it. With one kind of check there is one time, and it is
   the declared one: a second number could only repeat it. (Since
   decision 8 the time of a round follows from the two numbers and the
   lengths of the images. Nothing computes it yet.)
7. **What a board's `halt` must do** is written at `Board::halt`:
   - it does not return, and no task runs again;
   - it first brings the outputs of the product to their safe values,
     with nothing but the processor and the registers of devices: the
     reason for the halt may be that the kernel's memory has changed, so
     nothing in memory is to be trusted that is not kept twice and
     compared;
   - it takes no trap: it is called with interrupts off, and leaves them
     off;
   - what it calls can be followed by the check of the kernel's stack
     (ADR 0025), and what it needs of the stack is part of the bound;
   - it then stays where it is or resets the machine, as the product
     decides.

   A trap inside the kernel does not come here: it ends in a loop in
   assembly that uses nothing. Only a watchdog ends that loop (hardware
   phase).
8. **The images are checked a part at a time** (2026-12-14). The kernel
   keeps how far it has come, twice like everything it keeps: which
   image, how many of its bytes, and their checksum. A check goes on from
   there, for no more than the declared bytes, and never from one image
   into the next. At the end of an image the checksum is compared with the
   one in its trailer, which is read anew each time. After the last image
   the first comes again. Before the first task runs, every image is still
   checked whole.
   - **A change is found within two rounds.** If the part that changes has
     just been read, this round does not see it and the next one does. A
     round is as many checks as the images have parts, each image counted
     for itself.
   - **A changed length can take longer.** The length in a trailer says how
     far to read. If it has become greater and the region still has room,
     the kernel reads on to there before it compares. In the worst case
     that is the whole region, which for the kernel can be most of the
     flash. A length that is zero or has no room halts at once.
   - **The description names bytes, not the time of a round.** That time
     would be the number that a reaction time is compared with. But the
     generator would need the lengths of the images, which are known after
     linking only, and the number of kernel entries would differ from
     board to board. The bytes say directly how long interrupts wait.

## What it costs

- **Time with interrupts off.** A check computes its part of a checksum
  inside a kernel entry. No task runs meanwhile, and none is told. The
  longest entry in a run of the scenario `check` on the STM32U575 at
  160 MHz, counted by the processor:

  | Bytes at once | Cycles | Time |
  |---|---|---|
  | no check | 8 151 | 0.05 ms |
  | 256 | 25 441 | 0.16 ms |
  | 512 | 41 806 | 0.26 ms |
  | 1024 | 74 590 | 0.47 ms |
  | 2048 | 140 257 | 0.88 ms |
  | the image of the kernel, 14 112 bytes, in one go | 913 025 | 5.71 ms |

  That is 64 cycles for each byte. A shorter wait costs more wake-ups or
  a later discovery: the product chooses. A task that is due together with
  a check waits for it: with 4096 bytes at once the scenario printed one
  line a millisecond later on the device than on the emulators, in each of
  three runs.
- **The task that runs next pays for it** from its time budget, as for
  every kernel entry (HAZ-25).
- **Wake-ups.** One for every check that no other entry is near.
- **On the Cortex-M machines the clock stands still during a check**, as
  during every kernel entry: SysTick is stopped while the kernel runs.
  With a check every few milliseconds kernel time falls behind
  noticeably. A real board keeps time with a timer that runs on.

## What it does not do

- **A task whose image has changed runs changed code until the check has
  come round.** Memory protection still holds it in its own memory, and
  its fault means what the description says. Two rounds are how long this
  can last.
- **It does not check the checking code from outside.** A change in the
  kernel's image can break the check itself (ADR 0022).
- **It does not check what a board keeps and never uses again**, such
  as the values for the protection unit of a stopped task. They are
  compared before they are loaded.
- **It does not test memory cells** that hold no value kept twice: the
  memory of tasks, the stack of the kernel. Memory tests are for a real
  board.
- **The safe state of a real product** is not built: the emulated
  boards print the reason and end the emulation.

## Measurement

Scenario `check`: a check of 2048 bytes every 125 ms, a task that stops
at once and a task that sleeps. A round takes nine checks or fewer, and
the run lasts three seconds. `cargo xtask inject` changes one bit in the
image of the stopped task while the processor waits, in the first half of
the run. Nothing uses that image any more, so only the check can notice.

| | Halted for a bad image | Anything else |
|---|---|---|
| Three machines, 25 bits each | 75 | 0 |

Anything else fails the test. Two seeded faults must make it fail: a
changed image is found and nothing follows, and only the first image is
checked again. On the development machine every byte of two images is
changed at every place that the check can have reached, and each change is
found in the round in which it must be.

## Consequences

- HAZ-11 covers a change after the start; HAZ-08 the registers of tasks
  that do not run; HAZ-17 the time between checks; HAZ-10 names the
  contract of `halt`.
- New requirements REQ-CHK-001, REQ-CHK-002 and REQ-CFG-014.
- The tables of a system have a seventh entry, which is no table: the two
  numbers of the check. They are kept twice with them.
- The scenario `check` runs on the device too (ADR 0036, decision 9).
