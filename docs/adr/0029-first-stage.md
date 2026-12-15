# ADR 0029: A first stage starts only a signed system

Date: 2026-12-08. Status: accepted and built, on the emulated boards. What protects the first stage itself waits for a real board. Changed by ADR 0030: a list also has the version of the system (648 bytes), a board has two places for a system with a layout of their own, and a refusal is one line that names the reason for each place.

## TL;DR

The program that runs at reset is no longer the kernel but a first stage of 4.5 KiB (5.2 since ADR 0030). It is built with a public key, and it starts the kernel only if a list of the images of the system (where each starts, how long it is, its SHA-256) carries a valid LMS signature for that key and every image in flash is the one listed. Otherwise it says why and starts nothing. The build writes the list and signs it; the tool that signs counts the leaf of the key off in the key file before a signature leaves it. On all three emulated boards every scenario now starts through the first stage, a task image that is changed with its checksum written anew is refused, and so is a list that is changed to fit. The key of the emulated boards is public and protects nothing. Nothing protects the first stage or its key against being overwritten yet. Versions came with ADR 0030.

## ELI5

Until now the device checked its programs for damage, like looking whether a letter got wet. Now a doorman stands at the entrance with a list that carries the maker's seal: which programs belong inside, and a fingerprint of each. He checks the seal first, then every fingerprint, and only then opens the door. Someone who swaps a program is caught by the fingerprint, and someone who rewrites the list is caught by the seal. The doorman himself must be nailed to the floor, which only real hardware can do.

## Context

The checksum of an image (ADR 0022) finds a change that happens. Whoever
changes an image on purpose writes the checksum that fits it (THR-06).
The core can check an LMS signature (ADR 0028), and nothing on a device
called it.

Three things had to be settled: what is signed, who checks it, and who
signs.

A system is static (ADR 0003): a kernel image and one image for each
task, built together and of no use apart. So one signature for the
system is enough, and a signature for each program would only add the
question of whether the programs belong together.

The kernel cannot check the signature of the system it is part of: code
that is changed does not report that it is changed. The check belongs
to a program that is not part of what it checks and that cannot be
changed in the field.

## Decision

1. **A first stage runs at reset**, a program of its own at the start of
   the flash. It checks the system and then leaves for the kernel as the
   processor would start it at reset: on Cortex-M it points the processor
   to the kernel's vector table and takes the stack pointer and the start
   address from it; on RISC-V it jumps to the kernel's first instruction.
   Nothing of the first stage is used afterwards, and the kernel is the
   kernel it was: no line of it changed for this.
2. **What is signed is a list of the images**, of one length whatever it
   names (644 bytes; 648 since ADR 0030): how many images, from one to sixteen, and for each
   its address, its length and its SHA-256. Numbers have their least
   significant byte first, as the processors have them. The kernel is
   first. The signature follows the list, and both lie at a place that
   the first stage is built with. So the first stage finds both without
   reading either, and **uses no byte of the list before the signature is
   found valid**: there is nothing to parse that an attacker controls.
3. **The check is small and has no unsafe code** (`dertos-boot`, some
   sixty lines): the signature by the proven `lms::verify`, every hash by the
   proven `sha256`, then where the kernel starts. The board gives it the
   bytes of flash and enters the kernel, which are its only unsafe lines.
   The same crate writes the list for the build, so there is one
   statement of the format.
4. **Three refusals, each with a word**: `bad signature` (the list is not
   the signed one), `bad list` (a signed list that names no image, too
   many, or one outside the flash for a system: a mistake of the signer,
   not an attack), `bad image` (an image is not the one listed). A
   refusal starts nothing. What a device does then (wait for an update,
   blink) is the product's and comes with updates.
5. **The key is in the first stage**: the public key, 56 bytes, built
   in. A first stage trusts one key. Another key is another first stage.
6. **The kernel still checks the checksums** (ADR 0022, ADR 0026). The
   signature is checked once, at the start; the checksum is cheap enough
   to be checked again while the system runs, and finds what happens to
   flash by itself.
7. **The private key is a file**, and `dertos_config::release::sign`
   is the only code that signs with it. The file holds the seed, the
   name of the key, the height of its tree and the number of the next
   leaf. To sign, the tool takes that leaf, writes the file with the
   number after it, has the file put on the disk, and only then returns
   the signature. A crash costs a leaf and never uses one twice. A second
   file next to the key keeps two signings apart. A key whose leaves are
   used up signs nothing more. `cargo xtask key <file> [tree]` makes a
   key from the random numbers of the operating system, in a file that
   only its owner may read, and counting keeps it so.
8. **The key of the emulated boards is in the repository**
   (`boards/qemu/test-key.toml`) and says of itself that it is reused: it
   signs every system with the same leaf, which gives a key away, so that
   a system built twice is the same twice (ADR 0008). It is
   no secret and protects nothing. It shows that the mechanism works.
9. **The layout**: the first 16 KiB of the flash of every emulated
   machine are the first stage's, 12 for the program and 4 for the list
   and its signature (3.6 KiB with the largest tree). The generator lays
   a system out in what follows, as before. (ADR 0030 replaced this
   layout by two places, each with a head of four pages.)

## What shows that it works

- **Tests of the check** on the development machine, with systems signed
  by the model's signer (ADR 0028): a signed system starts at its first
  image; a bit changed in any image, in the list, in the signature, or
  another key, keeps it from starting, each with its reason; lists that
  make no sense are refused. Every fault that `cargo-mutants` seeds in
  the check and in the signing code is caught.
- **Every scenario on three boards starts through the first stage** and
  prints what it printed before.
- **Two tampered systems on three boards**: `forged` changes a bit in a
  task and writes the checksum anew, which the kernel alone would start,
  and ends with `bad image`; `relisted` also writes the list anew, with
  the old signature, and ends with `bad signature`.
- **Single bits** (ADR 0023), 225 for each on three boards: every one in
  the image of the kernel or of a task ends with `bad image`, and every
  one in the list or its signature with `bad signature`; anything else
  fails the check. Before, a bit in the kernel's own checking code could
  hang the machine; the code that checks the kernel is now outside it.
- **Seeded faults** (`cargo xtask deep`): a first stage that does not
  compare the hashes, one that does not need a signature, and a kernel
  that is left with the first stage's vector table must each fail a
  scenario.
- **The stack of the first stage has a bound** (ADR 0025): 1.6 KiB.

## What it costs

- **Flash**: 4.5 KiB for the first stage, most of it SHA-256, in 16 KiB
  that are set aside.
- **Time and energy at every start**: SHA-256 over every image, and some
  550 blocks for the signature. A system of the scenarios is 13 to 27
  KiB, so a start hashes some 750 to 1000 blocks. What that takes on a
  real processor is measured in the hardware phase; a device that wakes
  from its deepest sleep through a reset pays it every time.
- **A release needs the key**, and the key must be kept: see below.

## What it does not do

- **Nothing protects the first stage.** Whoever can write flash can
  write a first stage that checks nothing, or one with another key. On a
  device the first stage lies in flash that is locked against writing,
  and the debug port is closed. On the emulators it stands in for that
  and proves nothing about it. Since ADR 0040 the first is shown on the
  device.
- **Nothing checks the first stage.** Of 225 bits changed in it, a third
  made it refuse a good system or stop, a third made no difference, and
  a third hung the machine. None was seen to start a system that then
  did something else, but the systems were good ones: this does not show
  that a damaged first stage refuses a bad system. A watchdog deals with
  a hang (HAZ-12), and locked flash decays like any other.
  In the run of 2026-12-15 (commit fcb257d) 3 of 225 bits changed what
  the machine printed without stopping it; whether a system then started
  and did something else was not looked into.
- **No versions.** An older system with its valid signature starts. The
  list gets a version, and the first stage a memory of the newest it
  has started, with updates (the next step; done in ADR 0030).
- **A fault at the right instant.** The decision is a few comparisons. A
  glitch of the supply or the clock that turns one over starts a bad
  system (THR-12, hardware phase).
- **What is in flash after the start.** The signature is checked once.
  Whoever writes flash while the system runs is found at the next reset,
  or by the kernel's checksum only if he does not write that too.
- **Bytes outside the images.** A code region is larger than its image.
  The hash covers the image; the trailer after it is checked by the
  kernel, and the unused bytes between are covered by neither. A task
  can execute them only if it jumps there, which a task that is not
  already compromised does not do.
- **The keeping of a real key.** A file with a counter is right for
  development and shows the rule. It does not protect against a copy of
  the file that is used again (a backup, a snapshot, a second machine),
  and guidance for LMS (NIST SP 800-208) wants keys made and used inside
  a hardware module that cannot give them out. Whoever releases a
  product signs with such a module, and uses of this tool the format.
- **One key, no way to replace it.** A device whose key has leaked, or
  whose leaves are used up, needs a new first stage. A tree of height 5
  signs 32 times, which is 16 releases since each is signed for two
  places (ADR 0030); the larger trees take longer to make a key for
  (the tree of height 25 has 33 million leaves).

## Consequences

- New requirements REQ-BOOT-001 to REQ-BOOT-004, tested.
- New crate `dertos-boot`; `first` is a program of every board; the
  generator has `release`; `cargo xtask key`.
- `cargo xtask qemu` runs two more systems for each board;
  `cargo xtask inject` is strict for the kernel's image too and changes
  bits in the list, the signature and the first stage; `size`, `stack`
  and `reproducible` include the first stage.
- THR-06 and HAZ-11 say what is covered now. The first stage joins the
  trusted base.
- Next: a version in the list, two places for a system, and the steps of
  an update, proven in the core.
