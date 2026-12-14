# ADR 0040: A first stage that cannot be overwritten

Date: 2026-12-14. Status: accepted. Tried on the NUCLEO-U575ZI-Q. Set by
whoever makes a product; a run on request shows that it works.

## TL;DR

The first stage decides which system may start, so nothing may overwrite it. The flash of the STM32U575 can refuse to erase or write chosen pages of 8 KiB, by a setting of the chip that outlives the loss of power (an option byte). The first stage lies alone in the first page, and the words that it keeps lie in the two after it, so that page can be protected and the first stage still does all its work. `cargo xtask board guarded` shows it: it sets the protection, sees that erasing the first stage is refused, runs an update from the protected first stage, and takes the protection back. It is the kind that can be taken back. So it stops mistakes and whatever can write flash but not the chip's settings. It does not stop code with the rights of the kernel, or somebody at the debug port.

## ELI5

A small guard program checks every new program before the device may use it. If somebody could swap the guard, all its checking would be worth nothing. The chip has a switch that says "this page can no longer be changed". We tried it: with the switch on, the chip refuses to erase the guard, and the guard still does its job, because its notebook is on other pages. We use the switch in a way that lets us turn it off again. There is also a way that can hardly ever be undone; that is a decision for whoever makes the product.

## Context

- THR-06: a first stage that is overwritten checks nothing, or trusts
  another key. ADR 0029, ADR 0032 and ADR 0037 left this open.
- No task reaches the flash controller (ADR 0037). The kernel's image
  could, and so can the debug port.
- The chip (RM0456, 7.6.1): two areas in each bank of the flash, each from
  one page to another. An erase or a write in them is refused, and the
  controller reports it. The setting is an option byte: it outlives the
  loss of power, and counts once it is loaded, which a bit of the
  controller causes together with a reset.
- The same register has a bit `UNLOCK`. While it is one, the area can be
  changed and removed. Written as zero, it can be set again only by taking
  the chip's readout protection from level 1 back to 0, which erases the
  flash.

## Decision

1. **The first page is protected, and no other.** The first stage is
   linked into it alone. The two pages after it hold the words that it
   keeps (ADR 0037), and it must write them.
2. **`UNLOCK` stays one.** Nothing in this repository writes it as zero.
3. **The product sets it, not the first stage.** A first stage that wrote
   option bytes would be code that can also remove the protection, in
   every device and for good.
4. **It is not set while DeRTOS is developed**: every run on the device
   writes a first stage. A run of its own, `cargo xtask board guarded`,
   sets it and takes it back, and is made only when it is asked for by
   name. It writes the register only if it holds one of the two values that
   this run knows, and begins by taking back what a run that was cut off
   has left.

## Evidence

`cargo xtask board guarded`, on the device (REQ-BOOT-009):

- The chip refuses to erase the first page, and does not refuse the two
  after it.
- The scenario `update`, with its six starts, prints what it always does:
  the first stage keeps its words, installs a system, tries it and settles
  on it.

Without the protection the run fails, because the first stage can be
erased. With a protection that was left on, every other run fails, because
the tool cannot erase the first page, and `guarded` takes it back.

By hand, through the debug probe: the same erase and a write of sixteen
bytes succeed before the protection is set, are refused with a write
protection error and change nothing while it is set, and succeed again once
it is taken back. All other option bytes were the same before and after.

The probe reads flash through the chip's instruction cache when a system
has turned that on: the first attempts looked as if nothing had been
erased. What is read after a write counts only with the cache off.

## Consequences

- **The words that the first stage keeps are still open to other
  writers.** They cannot be protected this way. Whoever erases them makes
  the first stage forget the oldest version that may start (ADR 0037).
- **Code with the rights of the kernel can take the protection back**, by
  the same steps as the run does, and reset the chip. No task has these
  rights. Against that, and against somebody at the debug port, a product
  needs the lock of the area and the readout protection of the chip. Both
  are hard or impossible to undo and were not tried here.
- **A protected first stage is never updated.** A new key or a fault in it
  means that the protection is taken back first.
- A change of a bit in the first stage by the flash itself is neither
  prevented nor found (HAZ-11).
