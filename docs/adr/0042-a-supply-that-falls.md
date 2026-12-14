# ADR 0042: A supply that falls

Date: 2026-12-14. Status: accepted. Built for the NUCLEO-U575ZI-Q and
tried there; the kernel is unchanged.

## TL;DR

The chip can compare its supply with a voltage and raise an interrupt when the supply falls below it, also in the deepest sleep that the kernel uses. The board turns this on at 2.8 V. The interrupt is a device, `supply`, which a system's description gives to one task. That task waits for it and stops, and the description says that its fault means the safe state. So the system is in its safe state before the supply is gone, if there is time enough, which the product has to see to. On the device the chip's real monitor was made to report a low supply while the system slept, and the system went to its safe state. The supply itself was never lowered.

## ELI5

When a torch battery runs low, the light gets dim before it goes out. A computer in that state is dangerous: before it stops, it may do sums wrong. So the device now has a warning that rings while there is still enough power to work properly. One program does nothing but wait for that bell. When it rings, everything is brought to a safe stop. We rang the bell and saw it happen. We have not really run the battery down.

## Context

- HAZ-15: a processor outside its voltage range may do anything.
- The chip (RM0456, 10.6): a reset that cannot be turned off holds the
  chip below about 1.7 V (more by an option byte, which is not changed
  here). A monitor compares the supply with one of seven voltages from 2.0
  to 2.9 V. It works down to Stop 2, the deepest sleep that the kernel uses
  (ADR 0036), and is connected to a line that raises an interrupt.
- The reset protects the processor. It does not give a system time to
  bring what it controls into a safe state.

## Decision

1. **A device `supply`, for one task.** The interrupt is handled as every
   other: the kernel notifies the task that has the device (ADR 0017). The
   most urgent task of a system should have it.
2. **The answer is the description's**: the task stops, and its entry says
   `fault = "halt"` (ADR 0018). A system that has something to do first,
   such as storing a value, does it in that task.
3. **The task gets the line and not the monitor.** The register that sets
   the monitor lies among those that set the voltage of the processor and
   how deep it sleeps, which no task may reach. So the board sets the
   monitor up, for every system.
4. **2.8 V.** The board supplies 3.3 V, and the chip was seen to find it
   above each of the seven voltages. The higher the alarm, the more time
   is left. A product chooses for its own supply.
5. **A supply that is too low from the start** raises the interrupt when
   the board turns the monitor on. It waits until the kernel has started.

## Evidence

Scenario `supply`, on the device only: the task raises the line itself,
by the register that the chip has for that, and the system ends in its
safe state. Another task would go on.

By hand, with changed code of the board:

| What | Result |
|---|---|
| While the system sleeps, the monitor is switched to an input that is below its voltage | it wakes, safe state, three of three |
| The monitor is turned off at that time | no safe state: the other task runs to its end, the first waits on |
| The monitor is moved to 2.9 V at that time | no alarm, as it should be at 3.3 V: the other task runs to its end |
| The monitor compares that input from the start on | safe state as soon as the kernel has started |
| The line does not let the interrupt through, and the task raises it | no safe state: the other task runs to its end, the first waits on |

The debug probe keeps the clocks on in Stop (ADR 0036). So a wake-up by
the monitor from a Stop in which they stand still rests on the manual.

## Consequences

- HAZ-15 is covered on the device as far as a system has such a task, and
  as far as the supply leaves time. Nothing makes a system have one: it is
  a condition of use (SM-P3).
- **The time from the alarm to the reset is not known.** It depends on what
  the product stores in its supply and draws from it. It must be longer
  than the longest kernel entry (a part of the image check, ADR 0026), the
  wake-up and the task together. The product measures it.
- **A supply that is too high is not noticed**, and neither is one that
  falls faster than that.
- Until the kernel has started, the chip's own reset is all there is: the
  first stage and the start of the kernel run at any voltage above it.
- A supply that comes back after the alarm changes nothing: the safe state
  stays until a reset.
- The monitor runs in every system on this board. What it draws was not
  measured.
