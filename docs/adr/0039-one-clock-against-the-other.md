# ADR 0039: One clock against the other

Date: 2026-12-14. Status: accepted. Built for the NUCLEO-U575ZI-Q and
tested there; the kernel is unchanged.

## TL;DR

The device has two clocks that do not depend on each other: the crystal, which the kernel's time counts, and the chip's slow internal oscillator, which the watchdog counts. A new device, `counter`, counts the second one in every sleep state. A system's description gives it to one task. That task reads it each time it wakes by the kernel's clock and compares: the two must agree to about a tenth. If they do not, the task stops, and the description says that its fault means the safe state. Not feeding the watchdog would be no answer, because the oscillator that has failed may be the watchdog's own. Tried on the device with real faults: the kernel's clock at half its rate and an oscillator that does not run both end in the safe state, and a crystal that stops ends in a reset by the watchdog.

## ELI5

If you own one watch, you never know whether it is right. With two watches from different makers you at least notice when they disagree. The device has two clocks, and one of its programs now looks at both, again and again. If one says that twice as much time has passed as the other, the program cannot know which one is wrong. It knows that time can no longer be trusted, and brings everything to a safe stop. And if the clock that wakes the program stops altogether, the watchdog, which has the other clock, restarts the device.

## Context

- HAZ-13: time passes faster or slower than the kernel believes, or stops.
  Every deadline, time budget and time limit of the kernel rests on one
  clock. The proofs say what the kernel does with the time it is told, not
  that it is told the right one.
- Since ADR 0036 the kernel's clock counts the board's crystal of
  32 768 Hz, and the independent watchdog (ADR 0034) the chip's internal
  oscillator of about 32 kHz. Neither is made from the other.
- What was covered: a crystal that stops. The task that feeds the watchdog
  no longer wakes, and the watchdog resets the chip. Not covered: either
  clock at a wrong rate within the watchdog's window, and an internal
  oscillator that has stopped. The watchdog then never bites, and nothing
  noticed.

## Decision

1. **A device `counter`**: the first low-power timer of the chip (LPTIM1),
   which the board has count the watchdog's oscillator, divided by 32: one
   count is about a thousandth of a second. It has 16 bits and begins at
   zero again after a minute. It counts in every sleep state, Stop 2
   included.
2. **A task compares, not the kernel.** The kernel keeps one clock and
   stays as it is. The task knows the kernel's time without asking: it has
   just been woken at a time that it chose. It reads the counter at two
   such times, and the difference must be the time between them.
3. **A disagreement means the safe state**, not a missing feed. The task
   stops, and its entry in the description says `fault = "halt"` (ADR
   0018). If the watchdog's own oscillator has stopped, the watchdog waits
   forever, fed or not.
4. **How far the two may be apart is the system's choice.** The scenario
   allows a tenth. The oscillator is exact to a few percent: on this board
   it counted 101 for 100 ms and 1013 to 1014 for a second. A late wake-up
   of the task counts as a disagreement too, so the task is an urgent one,
   and the time between two comparisons is long against the time by which
   it can be late.
5. **The board turns the oscillator on.** Starting the watchdog does so
   too, but for the watchdog alone: the timer then counted nothing. The
   setting outlives a reset. So the board makes it at every start, or what
   a system sees would depend on what ran before it.
6. **While the probe holds the processor, the counter waits**, as the
   kernel's clock does. Otherwise every printed character would drive the
   two apart.

## Evidence

Scenario `clocks`, on the device only. A task feeds the watchdog and
compares the clocks after 100, 200 and 300 ms. The fourth time it sleeps
for 200 ms and takes them for 100, as if the kernel's clock ran at half its
rate, and the system must end in its safe state there.

Faults put into the board's code by hand, each run twice:

| Fault | What the counter said | End |
|---|---|---|
| The kernel's clock at half its rate | not read out | safe state at the first comparison |
| The watchdog's oscillator not running | 0 for 100 ms | safe state at the first comparison |
| The crystal turned off after 200 ms | | the watchdog resets the chip |

That the counter runs on in a real Stop 2 is shown without the debug probe
(`cargo xtask board alone`, ADR 0036): in a sleep of a second it counted
1013 and 1014 while a timer that Stop 2 stops counted nothing. With the
counter not allowed to run in Stop it counted 0, and the run failed.

## Consequences

- HAZ-13 is covered on the device as far as a system has such a task.
  Nothing makes a system have one: it is a condition of use (SM-P2).
- **Which clock is wrong is not known.** The system stops either way.
- **Small errors pass.** A clock that is wrong by less than the oscillator's
  own error cannot be told from a right one.
- **Both wrong by the same part** is not noticed. One cause that could do
  it, a supply out of its limits, is HAZ-15 (ADR 0042).
- **After the safe state the watchdog still runs**, and nobody feeds it: it
  resets the chip within its time. A product whose safe state must last
  decides what its first stage does after such a reset (SM-B20).
- A task has at most four regions (ADR 0013). The stack, the code and two
  devices are four, so a task that has the watchdog and the counter has no
  region left for variables that outlive its stack. A system that needs one
  gives the counter to another task.
- The oscillator now runs in every system on this board, also in one
  without a watchdog. What that costs was not measured.
- The emulated machines have no second clock of this kind, so `ci` builds
  the scenario and does not run it.
