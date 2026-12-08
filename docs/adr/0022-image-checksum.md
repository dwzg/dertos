# ADR 0022: The kernel checks a checksum of every image before a task runs

Date: 2026-12-07. Status: accepted and built, on the emulated machines only.

## TL;DR

The code region of the kernel and that of every task end in two words: how long the image is, and its checksum (CRC-32C). The build writes them once an image is linked. When the system starts, the kernel computes the checksum of every image again and halts if one does not fit, before any task has run. The function that computes the checksum is part of the proven core: it is proven to compute CRC-32C, and that a change within any one byte changes the checksum. The check is against flash that decays, not against an attacker, who can compute a checksum too; that is the signature of ADR 0029, which is on a list of the images in a place of its own.

## ELI5

Before a long journey the driver walks around the lorry and counts the boxes against the delivery note. If a box is missing or a stranger one has appeared, the lorry stays in the yard. The note does not stop a thief who also rewrites the note; for that the note needs a seal, which comes later.

## Context

A program in flash can change without anybody writing to it: a cell loses
its charge over the years, faster when it is hot, or is disturbed while a
neighbour is written (HAZ-11). The processor then executes other
instructions or reads other constants than the ones that were built, proven
and tested. Nothing in DeRTOS noticed: memory protection keeps tasks apart,
and the check of the kernel's state looks at RAM (ADR 0010).

ADR 0010 planned a checksum of the image at start-up and in the
background, sharing its place with the signature of secure boot.

## Decision

1. **An image is what a code region holds.** The kernel has one code
   region and every task has one (ADR 0014), and each program is linked
   into its own. So there is one rule for all of them, and the kernel finds
   every image in the region table that it has anyway: the regions that can
   be executed.
2. **The last two words of a code region are its trailer.** The first is
   the number of bytes that the image takes, counted from the start of the
   region. The second is the checksum of those bytes. Both have the least
   significant byte first. The linker script of every program keeps the
   two words free and fails the link if the program reaches them.
3. **The build writes the trailer.** `cargo xtask` takes the bytes of each
   linked program as they will lie in flash, and writes their number and
   their checksum into the program's file. The emulator, and later a tool
   that writes flash, loads that file and nothing else.
4. **The checksum is CRC-32C** (Castagnoli), the one of iSCSI and SCTP.
   By the literature it detects every change of one, two or three bits in
   an image of any size that DeRTOS can have, every change of an odd
   number of bits and every burst of up to 32 bits, and any other change
   escapes with a chance of one in 2^32. Of this only a part is proven
   here (5). It is computed bit by bit, without a table: eight shifts for
   every byte.
5. **The function is in the proven core**, and takes a checksum one byte
   further: the checksum of some bytes and one more, from the checksum of
   those bytes. The shell reads the bytes however its board lets it. Lean
   proves that the function never fails, that it computes CRC-32C as the
   specification states it, and that two images which differ within one
   byte, and nowhere else, have different checksums. The reference model
   states CRC-32C the other way round (most significant bit first), and
   Kani compares the two for every checksum and every byte.
6. **The kernel checks every image when it starts**, once the
   configuration is validated and before a task is prepared: the length
   must be more than nothing and fit the region, and the checksum must be
   the one in the trailer. Otherwise the kernel halts with a reason of its
   own, `BadImage`. An image of no bytes is refused, so that memory which
   holds only zeros, where nothing was loaded, is not taken for a program.
7. **A board reads a byte of flash for the kernel**, by its address. That
   is the one new line of unsafe code. It is a volatile read, because the
   kernel's code region can begin at address zero (it does on the
   Cortex-M4 machine), where Rust has no objects.
8. **Kernel time begins when the kernel has started.** Reading every
   image takes time, and not the same on every machine. The clock of the
   Cortex-M machines stood still until the kernel started anyway; the
   RISC-V machine counted from reset, and its board now sets the time to
   zero once the kernel has started.

### Why the length is stored, and not the whole region summed

The whole region would need no length. But the kernel's region on the
emulated machines is megabytes of which the image takes twenty kilobytes,
a device would spend its first second after every reset summing empty
flash, and what "empty" reads as differs between flash and the emulator.

### Why not in the background too

ADR 0010 also wanted the check repeated while the system runs. That is
not built yet, for two reasons. A task that could read every image would
undo what ADR 0014 gained: no task reads the code of the kernel or of
another task. And the kernel does nothing in the background: it runs only
when it is entered, and a kernel entry that sums twenty kilobytes would
take longer than every budget. It needs a design of its own: a few bytes
at every entry, or a task that the kernel lets read. It moves to step 5.7,
where every diagnostic gets its interval. (Built in ADR 0026: the kernel
checks every image again at a declared interval.)

## Consequences

- A system whose kernel image or task image has changed in flash does not
  start (HAZ-11), provided the change is one that the checksum detects and
  the part of the kernel that checks still works. The kernel checks its
  own image with code from that image: a change that breaks the check
  itself can go unnoticed. Only something outside the image closes that
  gap: the first stage (ADR 0029), or a watchdog.
- A change after start-up is not noticed until the next start.
- The check is not a protection against an attacker (THR-03): whoever can
  write flash can write a fitting trailer. The signature of ADR 0029 is
  on a list of the SHA-256 of every image; the trailer itself is in no
  list.
- Starting takes longer: in the order of a hundred instructions for
  every byte of every image, which is an estimate and not measured, so
  one to three million instructions for the scenarios. Nothing is known
  yet about a real board, where a table of 256 words or the chip's own
  CRC unit would be the remedies.
- The build has one more step, and the linked programs one more section.
  A wrong trailer keeps a system from starting; it cannot make a changed
  image pass, except together with a kernel that does not check.
- The check of the shell is tested, not model-checked: Kani does not run
  on the shell crate.
- A new scenario, `image`, has a task whose trailer the build spoils on
  purpose, and must end with the halt before the task has run, on all
  three machines. Every other scenario shows that intact images pass.
