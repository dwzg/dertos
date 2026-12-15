# ADR 0047: a device's key is read by one task

Date: 2026-12-15. Status: accepted and built, on three emulated boards and the NUCLEO-U575ZI-Q.

## TL;DR

A device keeps a secret key of 32 bytes in a page of its flash that no system's code covers. A system gives that page to one task as the device `key`, the way it gives a task the registers of a UART; the memory protection stops any other task that reads it. The task that has the key answers others with a tag: HMAC-SHA-256 (ADR 0046) of the number of the task that asks and of its four words, cut to 16 bytes. So a task can have what it says itself vouched for, and nothing that another task says. The new scenario `keys` shows it on every board: tags that match those made with the key when the task was built, and a task that reads the page and is stopped. The key that `cargo xtask` puts there is no secret; a product puts its own into each device and closes the debug port.

## ELI5

A notary keeps the office stamp in a drawer that only the notary can open. You bring a letter, the notary stamps it, and the stamp says who brought it, so nobody can have a letter stamped in somebody else's name. The other clerks in the building cannot reach the drawer, and one who tries is sent home. The building's caretaker (the kernel) still has a key to every room, and so does anyone with a crowbar at the back door (a debug probe), which is why a finished device has that door welded shut.

## Context

- THR-07: a compromised task must not extract a key. The user moved the
  key service to Phase 7 on 2026-12-07; the protocol is Modbus RTU (ADR
  0046), whose answers are to carry a tag.
- THR-01 named "a region for secrets outside every task's code" as open.
- A device is already the way one task, and only one, reaches memory that
  is not its own (ADR 0017): its registers are a region of that task, and
  the validator refuses to give a device to two.
- The head of the second place (ADR 0030) has a page that nothing uses:
  its first page has the words of the emulated boards, its second the list
  that waits to be installed, its last the list; the third is free. No
  system's flash covers it, an update does not touch it, and a page is what
  the device's flash erases at once.

## Decision

1. **The key is a device.** Every board has a device `key`: the third page
   of the second half of its flash. A system that gives it to a task gives
   that task the page as a region, to read and write; the flash of the
   device refuses to be written that way, and on an emulated board a task
   could only change its own key. Nothing else in the kernel or the
   generator is new.
2. **The key has 32 bytes, at the start of the page.** The library
   `dertos-qemu-keys` reads them for the task that has the page, with
   volatile reads: the one unsafe line, listed as an exception in
   `xtask/src/tasks.rs`. A task without the page that calls it is stopped.
3. **What the keeper answers is a tag**, not the key: HMAC-SHA-256 with
   the key of the number of the asking task, in four bytes, followed by the
   four words of the message, each least significant byte first, cut to the
   first 16 bytes, as RFC 4868 does for IPsec. The number comes from the
   kernel, not from the message, so a task cannot have a tag made in the
   name of another. Who may ask is said by the system's channels, as for
   any message. No message stops the keeper, so a task that may ask
   cannot keep the others from their tags (found by the second proof
   audit, 2026-12-15).
4. **The keeper makes the key ready once.** `dertos_core::hmac::keyed`
   hashes the key's two blocks, and `mac` takes it from there (RFC 2104,
   section 4): two blocks per tag instead of four. On the device a tag takes
   16 ticks of the 32 768 Hz clock, about 0.5 ms; with the key not made
   ready it took 26 to 31.
5. **`cargo xtask` writes the key** into the page with every system it
   loads, on the emulators as bytes at that address and on the device in
   the bytes it writes over the head of the second place. The key is
   `TEST_KEY` of `boards/qemu/layout.rs`: 32 bytes of text that say it is
   no secret.
6. **The scenario `keys`**, on every board: `keeper` has the key, `asker`
   may send to it, `snoops` may not. The asker sends two messages and
   compares each answer with the tag made with `TEST_KEY` when it was
   built, and with the tag the same message would have from the snoop; the
   snoop reads the page and is stopped. Each step waits for a slot of its
   own of 10 ms: computing a tag takes half a millisecond on the device
   and next to nothing in an emulator, which counts instructions, and in a
   slot it fits in the same printed millisecond on both.

## Evidence

- `keys`: as expected on mps2-an505, mps2-an386, riscv32-virt and the
  NUCLEO-U575ZI-Q.
- Control: with another key written into the page, the asker's check
  fails and the scenario does not match.
- Host tests of `tag`: it is the start of the HMAC of the number and the
  words; another task or another key gives another tag.
- Measured on the device, in ticks: making the key ready ends at tick 19
  of the 31 that print as millisecond 0; the two tags end at ticks 348 and
  679, where 359 and 687 are the last of their milliseconds.

## Consequences

- The first stage, the kernel and a debug probe can read the key. A
  product closes the debug port (RDP) and trusts the first stage and the
  kernel, which are its trusted base anyway (SM-P8). TrustZone would keep
  the kernel out too; it is not used.
- Each device needs a key of its own, put there when it is made, and the
  page is erased by nothing that DeRTOS does. How a product makes and
  records keys is its own (SM-P8).
- The page is written whole by `cargo xtask` on the device; the key there
  changes with every run, to the same bytes.
- Next: Modbus RTU on the device's serial port, whose answers carry a tag
  from the keeper.
