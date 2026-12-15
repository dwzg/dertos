//! The device: a board on the desk, which a debug probe reaches.
//!
//! `cargo xtask board` puts a scenario into the flash of the device, lets
//! it run from its first stage, and compares what it prints, through the
//! probe, with what the emulated machines must print. It is no part of
//! `ci`, which must pass where no board is.
//!
//! An emulator puts what a scenario prints and what the UART sends into
//! one file, in the order in which they happen. The device has two ways
//! out: what is printed comes through the probe, which stops the
//! processor for every character, and what the UART sends comes through
//! the serial port that the probe is as well. Which of two bytes on two
//! ways was first cannot be told. So each is compared in its own order:
//! what an emulator must print has to be what the device printed and what
//! its UART sent, laid into each other in some way.
//!
//! Two scenarios of the device alone end when its watchdog resets the chip
//! (ADR 0034). The probe stops the processor at its first instruction
//! after a reset and gives up, so what the chip did is read from it
//! afterwards: the chip keeps what caused each reset since it was last told
//! to forget, and is told so before every run. It keeps likewise whether
//! it has been in Stop, the deepest of its sleep states (ADR 0036): it
//! must have been in a scenario in which the kernel let it sleep that
//! deep, and in no other. A reset forgets that, so a scenario that ends
//! by the watchdog does not say.
//!
//! In the scenario `modbus` this is the master of a slave on the device's
//! serial line (`crate::modbus`, ADR 0048): what the UART sends there is
//! for the master, which checks it, and only the order of the kernel
//! entries is compared, since when the master sends depends on the
//! computer. In the reference application, the scenario `node` (ADR 0049),
//! it is the master too, and even that order depends on the computer: only
//! a summary is compared, which tasks ran, how deep the chip slept and how
//! the system ended.
//!
//! While the probe is connected it keeps the clocks of the chip on in
//! Stop, so one run goes without it: the chip is started, left alone, and
//! asked afterwards how long it slept (`alone`).
//!
//! Three runs are made only when they are asked for by name, because they
//! change settings of the chip that outlive the loss of power, and put them
//! back: `guarded` has the chip protect the first stage against writing
//! (ADR 0040), `watched` has it start its watchdog at reset (ADR 0041),
//! `corrected` has it check the RAM that the system uses (ADR 0045).

use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::thread;
use std::time::Duration;

use crate::assurance::pinned;
use crate::{
    Board, Loaded, Result, Tampering, beside, build_board, bytes_of, capture, layout, path_str,
    regions, root, run, run_scenario,
};

/// The device: a board on the desk, which a debug probe reaches. `ci`
/// builds for it; `cargo xtask board` runs on it what it can run.
pub const DEVICE: Board = Board {
    name: "nucleo-u575",
    target: "thumbv8m.main-none-eabi",
    runner: "probe-rs",
    machine: &["--chip", "STM32U575ZITxQ"],
};

/// The row of the debug probe's tool among the documented tools.
const TOOL: &str = "probe-rs";

/// How long a scenario may run on the device before it counts as hung.
/// The comparison with the model in `selftest` takes six minutes.
pub const TIMEOUT: Duration = Duration::from_secs(600);

/// What the debug probe prints when a program has ended, after what the
/// program has printed.
pub const PROBE_ENDS: &str = "Firmware exited";

/// The scenarios of every board, all of which run on the device. Those of
/// the device alone run after them.
const ON_DEVICE: &[&str] = &[
    "schedule",
    "faults",
    "isolation",
    "ipc",
    "notify",
    "irq",
    "supervisor",
    "sleep",
    "budget",
    "timeout",
    "image",
    "check",
    "selftest",
    "keys",
    layout::UPDATE.0,
];

/// The run in which the first stage finds a record of its own whose
/// writing was cut off, after which the scenario must run as ever, and the
/// program that leaves such a record (ADR 0037).
const CUT: (&str, &str) = ("cut", "schedule");

/// The run without the debug probe, and its program, which takes the place
/// of the first stage (ADR 0036).
const ALONE: &str = "alone";

/// The run with the first stage protected against writing, and its
/// scenario, in which the first stage writes the words that it keeps and
/// installs a system (ADR 0040).
const GUARDED: (&str, &str) = ("guarded", layout::UPDATE.0);

/// The run with the watchdog started by the reset, its scenario, in which
/// a task feeds the watchdog until it sees another hang, and one in which
/// nobody feeds it (ADR 0041).
const WATCHED: (&str, &str, &str) = ("watched", "watchdog", "schedule");

/// The run with the RAM that the system uses checked by the chip, the
/// scenario in which wrong bits are planted in it, and one that runs as
/// ever (ADR 0045).
const CORRECTED: (&str, &str, &str) = ("corrected", layout::PLANTED, "schedule");

/// How long the chip is left alone: that program waits for a second, is in
/// Standby for half a one and sleeps for one, or the watchdog ends it
/// after four.
const LEFT_ALONE: Duration = Duration::from_secs(8);

/// The registers of the processor that a debugger uses: what stops it, at
/// a reset among others, and whether a debugger has it. And what lets the
/// processor go in the second.
const STOPS_AT: &str = "0xE000EDFC";
const HELD: &str = "0xE000EDF0";
const LET_GO: u32 = 0xA05F_0000;

/// Runs on the device every scenario that it can run, or `scenario`.
pub fn check(scenario: Option<&str>) -> Result {
    let runs: Vec<&str> = ON_DEVICE
        .iter()
        .chain(DEVICE.laid_out().own)
        .chain([&CUT.0, &ALONE])
        .copied()
        .filter(|run| *run != CORRECTED.1)
        .collect();
    let on_request = [GUARDED.0, WATCHED.0, CORRECTED.0];
    let chosen = match scenario {
        None => runs.clone(),
        Some(one) if runs.contains(&one) || on_request.contains(&one) => vec![one],
        Some(_) => {
            let (runs, on_request) = (runs.join(", "), on_request.join(", "));
            let name = DEVICE.name;
            return Err(format!("the {name} runs: {runs}; on request: {on_request}").into());
        }
    };
    let (version, tool) = (pinned(TOOL)?, DEVICE.runner);
    let installed = capture(&root(), tool, &["--version"])?;
    if version.is_empty() || !installed.contains(&version) {
        let installed = installed.trim();
        return Err(format!("{tool} is to be {version}, and is {installed}").into());
    }
    build_board(&DEVICE)?;
    for name in chosen {
        if name == ALONE {
            alone()?;
        } else if name == CUT.0 {
            run_scenario(&DEVICE, CUT.0, CUT.1, Tampering::Cut)?;
        } else if on_request.contains(&name) {
            // What a run that was cut off has left is put back first.
            delivered()?;
            let ran = if name == GUARDED.0 {
                guarded()
            } else if name == WATCHED.0 {
                watched()
            } else {
                corrected()
            };
            delivered()?;
            ran?;
        } else {
            run_scenario(&DEVICE, name, name, Tampering::None)?;
        }
    }
    Ok(())
}

/// The register of the chip that says what caused its resets (RM0456), the
/// bit that is set when the watchdog did, and the bit that makes the chip
/// forget them all.
const RESETS: &str = "0x46020CF4";
const BY_WATCHDOG: u32 = 1 << 29;
const FORGET: u32 = 1 << 23;

/// The register of the chip's power controller that says whether it has
/// been in Stop, the bit that says so, and the bit that clears it.
const POWER: &str = "0x46020838";
const WAS_STOPPED: u32 = 1 << 1;
const CLEAR_STOPPED: u32 = 1;

/// The register at `address` of the device.
fn read(address: &str) -> Result<u32> {
    let read = [&["read"], DEVICE.machine, &["b32", address, "1"]].concat();
    let printed = capture(&root(), DEVICE.runner, &read)?;
    // The probe prints the address and the word, in hexadecimal.
    let word = printed.split_whitespace().last().unwrap_or_default();
    u32::from_str_radix(word, 16).map_err(|_| format!("cannot read {address}: {printed}").into())
}

/// Writes `word` to the register at `address` of the device.
fn write(address: &str, word: u32) -> Result {
    let word = format!("{word:#x}");
    let write = [&["write"], DEVICE.machine, &["b32", address, word.as_str()]].concat();
    run(&root(), DEVICE.runner, &write)
}

/// Whether the watchdog has reset the device since it was last told to
/// forget.
pub fn bitten() -> Result<bool> {
    Ok(read(RESETS)? & BY_WATCHDOG != 0)
}

/// Whether the device has been in Stop since it was last told to forget.
pub fn stopped() -> Result<bool> {
    Ok(read(POWER)? & WAS_STOPPED != 0)
}

/// The registers and bits that let the backup registers be written, which
/// hold the words that a system leaves for the first stage (ADR 0037): the
/// clock of the power controller, the lock of the backup domain, and the
/// bus clock of the backup registers.
const BACKUP: [(&str, u32); 3] = [
    ("0x46020C94", 1 << 2),
    ("0x46020828", 1),
    ("0x46020CA8", 1 << 21),
];

/// Tells the device to forget what caused its resets, the other bits of
/// that register staying, that it has been in Stop, and the words that a
/// system has left for the first stage, as a device does that has been
/// without power.
fn forget() -> Result {
    write(RESETS, read(RESETS)? | FORGET)?;
    write(POWER, CLEAR_STOPPED)?;
    for (register, bit) in BACKUP {
        write(register, read(register)? | bit)?;
    }
    let words = format!("{:#x}", DEVICE.laid_out().words());
    let zeros = [
        &["write"],
        DEVICE.machine,
        &["b32", words.as_str(), "0", "0", "0", "0", "0"],
    ];
    run(&root(), DEVICE.runner, &zeros.concat())
}

/// What names the serial port of the debug probe, where there are several.
const SERIAL: &str = "DERTOS_SERIAL";

/// The rate of the UART of the device, in bits a second, which the board
/// sets (`boards/qemu/src/nucleo.rs`).
const RATE: &str = "230400";

/// What the UART of the device sends first, when its wire is held: the
/// `MARK` of the board.
const MARK: &[u8] = b"uart\n";

/// How long the last bytes of the UART may take through the probe.
const LAST_BYTES: Duration = Duration::from_millis(300);

/// The serial port of the debug probe: the one that `SERIAL` names, or the
/// only one that a probe on USB is.
pub fn serial() -> Result<String> {
    if let Ok(port) = std::env::var(SERIAL) {
        return Ok(port);
    }
    let mut ports = Vec::new();
    for entry in fs::read_dir("/dev")? {
        let name = entry?.file_name().to_string_lossy().into_owned();
        if name.starts_with("cu.usbmodem") {
            ports.push(format!("/dev/{name}"));
        }
    }
    match ports.as_slice() {
        [port] => Ok(port.clone()),
        _ => Err(format!("{SERIAL} must name the serial port of the probe: {ports:?}").into()),
    }
}

/// Writes what the UART of the device sends into a file, for as long as
/// it lives.
pub struct Listener {
    copy: Child,
    heard: PathBuf,
}

impl Listener {
    /// Begins to listen, and to write into the file `heard`.
    pub fn new(heard: &Path) -> Result<Self> {
        let name = serial()?;
        // Bytes as they come, and at the rate of the board. Both hold for
        // as long as the port is open.
        let port = File::open(&name)?;
        run(&root(), "stty", &["-f", &name, RATE, "raw", "-echo"])?;
        let copy = Command::new("cat")
            .stdin(port)
            .stdout(File::create(heard)?)
            .spawn()?;
        let heard = heard.to_path_buf();
        Ok(Self { copy, heard })
    }

    /// What the UART has sent since the board marked that its wire is
    /// held: nothing, if the board never did. See [`marked`].
    pub fn heard(self) -> Result<Vec<u8>> {
        thread::sleep(LAST_BYTES);
        let file = self.heard.clone();
        drop(self);
        Ok(marked(&fs::read(file)?))
    }
}

/// What `all` holds after the first mark of the board, without the marks
/// of the starts that follow a reset, and without what the wire carried
/// before each of them while it was not held: what follows the last line
/// before a mark.
fn marked(all: &[u8]) -> Vec<u8> {
    let at = all.windows(MARK.len()).enumerate();
    let marks: Vec<_> = at
        .filter(|(_, bytes)| *bytes == MARK)
        .map(|(at, _)| at)
        .collect();
    let mut heard = Vec::new();
    for (mark, next) in marks
        .iter()
        .zip(marks.iter().skip(1).map(Some).chain([None]))
    {
        let part = &all[mark.saturating_add(MARK.len())..next.copied().unwrap_or(all.len())];
        let lines = match next {
            Some(_) => part
                .iter()
                .rposition(|byte| *byte == b'\n')
                .map_or(0, |at| at.saturating_add(1)),
            None => part.len(),
        };
        heard.extend_from_slice(&part[..lines]);
    }
    heard
}

impl Drop for Listener {
    /// Ends the listening, also when the run that it belongs to fails.
    fn drop(&mut self) {
        // One that has ended already is ended.
        self.copy.kill().ok();
        self.copy.wait().ok();
    }
}

/// Whether `whole` is `first` and `second` laid into each other: every
/// byte of it is the next of the one or the next of the other, and none
/// of either is left.
pub fn merged(whole: &[u8], first: &[u8], second: &[u8]) -> bool {
    if whole.len() != first.len().saturating_add(second.len()) {
        return false;
    }
    // After so many bytes of `first`, the counts of bytes of `second` that
    // can have been taken with them.
    let mut reached = vec![false; second.len().saturating_add(1)];
    for taken in 0..=first.len() {
        for of_second in 0..=second.len() {
            // The last byte of the whole so far is the last that was taken
            // of the one or of the other.
            let last = whole.get(taken.saturating_add(of_second).wrapping_sub(1));
            let of_first =
                taken > 0 && reached[of_second] && last == first.get(taken.wrapping_sub(1));
            let of_the_second = of_second > 0
                && reached[of_second.wrapping_sub(1)]
                && last == second.get(of_second.wrapping_sub(1));
            reached[of_second] = (taken == 0 && of_second == 0) || of_first || of_the_second;
        }
    }
    reached[second.len()]
}

/// The Intel HEX file that puts each of `pieces` at its address.
fn hex(pieces: &[(u32, Vec<u8>)]) -> String {
    // A record: the count of its bytes, where they go, its kind, the
    // bytes, and what makes the sum of all of them zero.
    let record = |kind: u8, place: [u8; 2], bytes: &[u8]| {
        let count = u8::try_from(bytes.len()).expect("a record is short");
        let head = [count, place[0], place[1], kind];
        let all = head.iter().chain(bytes).copied();
        let sum = all.clone().fold(0_u8, u8::wrapping_add);
        let digits = all.chain([sum.wrapping_neg()]);
        let digits: String = digits.map(|byte| format!("{byte:02X}")).collect();
        format!(":{digits}\n")
    };
    let mut file = String::new();
    for (start, bytes) in pieces {
        let (mut address, mut rest) = (*start, bytes.as_slice());
        while !rest.is_empty() {
            // A record says the lower half of its address and stays
            // within what the upper half names, which a record before it
            // says.
            let [upper @ .., high, low] = address.to_be_bytes();
            let room = usize::from(!u16::from_be_bytes([high, low])).saturating_add(1);
            let (line, after) = rest.split_at(rest.len().min(16).min(room));
            file += &record(4, [0, 0], &upper);
            file += &record(0, [high, low], line);
            address = address.wrapping_add(u32::from(u8::try_from(line.len()).expect("short")));
            rest = after;
        }
    }
    file + &record(1, [0, 0], &[])
}

/// Writes `system`, the one of `scenario`, to the flash of the device,
/// all but its first stage: every image and its trailer, the list with
/// its signature, erased pages where the first stage keeps its words and
/// over the head of the second place, as on a new device (ADR 0037), and
/// the system that the scenario of an update has received, whose list is
/// in that head, and the device's key, which is there too (ADR 0047).
fn flash(scenario: &str, system: &Loaded) -> Result {
    let (board, laid_out) = (&DEVICE, DEVICE.laid_out());
    let (kept, size) = laid_out.kept();
    let (head, length) = laid_out.head(1);
    let mut second = vec![ERASED; usize::try_from(length)?];
    let mut pieces = vec![
        (kept, vec![ERASED; usize::try_from(size)?]),
        (system.list.1, fs::read(&system.list.0)?),
    ];
    for (file, address) in system.received.iter().chain([&system.key]) {
        let bytes = fs::read(file)?;
        let offset = usize::try_from(address.wrapping_sub(head))?;
        match second.get_mut(offset..offset.saturating_add(bytes.len())) {
            Some(within) => within.copy_from_slice(&bytes),
            None => pieces.push((*address, bytes)),
        }
    }
    pieces.push((head, second));
    for (program, region) in system.programs.iter().zip(regions(board, scenario).0) {
        // The trailer is the last two words of the code region.
        let trailer = region.base.saturating_add(region.size).saturating_sub(8);
        pieces.push((region.base, fs::read(bytes_of(program))?));
        pieces.push((trailer, fs::read(beside(program, ".trailer"))?));
    }
    let file = root().join("target/images").join(board.name);
    let file = file.join(format!("{scenario}.hex"));
    fs::write(&file, hex(&pieces))?;
    let download = ["--binary-format", "hex", path_str(&file)?];
    let download = [&["download"], board.machine, &download].concat();
    run(&root(), board.runner, &download)
}

/// What a byte of flash reads as when it is erased.
const ERASED: u8 = 0xFF;

/// How often the writing of a record is cut off, each time a little later,
/// before it counts as never cut off in the middle. Some ten times do.
const CUTS: usize = 60;

/// Leaves a record that the flash cannot read where the first stage looks
/// for its own: starts the program that cuts off the writing, which resets
/// the device, until it finds such a record.
fn cut() -> Result {
    let program = DEVICE.release().join(CUT.0);
    for _ in 0..CUTS {
        let mut probe = Command::new(DEVICE.runner);
        probe.arg("run").args(DEVICE.machine).arg(&program);
        if probe.stdin(Stdio::null()).output()?.status.success() {
            return Ok(());
        }
    }
    Err(format!("{CUTS} writes were cut off, and the flash can read what each left").into())
}

/// The flash controller of the device (RM0456, 7.9): its two keys, its
/// status, its control, and the first of the areas of the first bank that
/// are protected against writing.
const FLASH_KEY: &str = "0x40022008";
const FLASH_OPTION_KEY: &str = "0x40022010";
const FLASH_STATUS: &str = "0x40022020";
const FLASH_CONTROL: &str = "0x40022028";
const FLASH_GUARDED: &str = "0x40022058";

/// The other option bytes, and two bits of them: software starts the
/// watchdog, and not the reset; the third RAM block is not checked.
const FLASH_CHOSEN: &str = "0x40022040";
const WATCHDOG_BY_SOFTWARE: u32 = 1 << 16;
const UNCHECKED: u32 = 1 << 23;

/// The words that unlock the control register, and the option bytes.
const FLASH_KEYS: [u32; 2] = [0x4567_0123, 0xCDEF_89AB];
const FLASH_OPTION_KEYS: [u32; 2] = [0x0819_2A3B, 0x4C5D_6E7F];

/// Status: busy; the errors, cleared by writing them; that of them which
/// says that a place is protected.
const FLASH_BUSY: u32 = 1 << 16;
const FLASH_ERRORS: u32 = 0x20FA;
const FLASH_REFUSED: u32 = 1 << 4;

/// Control: erase a page, whose number is in the bits from 3 on; start
/// that; write the option bytes; load them, which resets the chip; locked.
const FLASH_ERASE: u32 = 1 << 1;
const FLASH_START: u32 = 1 << 16;
const FLASH_OPTIONS: u32 = 1 << 17;
const FLASH_LOAD: u32 = 1 << 27;
const FLASH_LOCKED: u32 = 1 << 31;

/// The first page alone, which is the first stage. The topmost bit is one:
/// written as zero it would make the area one that cannot be taken back.
const FIRST_PAGE: u32 = 0xFF80_FF80;

/// Unlocks the flash controller of the device.
fn unlock() -> Result {
    if read(FLASH_CONTROL)? & FLASH_LOCKED != 0 {
        FLASH_KEYS
            .iter()
            .try_for_each(|key| write(FLASH_KEY, *key))?;
    }
    write(FLASH_STATUS, FLASH_ERRORS)
}

/// Waits until the flash controller has done what it was told, and returns
/// the errors that it reports.
fn flash_done() -> Result<u32> {
    while read(FLASH_STATUS)? & FLASH_BUSY != 0 {}
    Ok(read(FLASH_STATUS)? & FLASH_ERRORS)
}

/// Writes `to` into the option register at `address`, and has the chip
/// load it, which resets the chip. It outlives the loss of power, until
/// [`delivered`] puts it back.
fn option(address: &str, to: u32) -> Result {
    unlock()?;
    for key in FLASH_OPTION_KEYS {
        write(FLASH_OPTION_KEY, key)?;
    }
    write(address, to)?;
    let taken = read(address)?;
    if taken != to {
        return Err(format!("{to:#x} was to be written, and {taken:#x} would be").into());
    }
    write(FLASH_CONTROL, FLASH_OPTIONS)?;
    let errors = flash_done()?;
    if errors != 0 {
        return Err(format!("the option bytes are not written: {errors:#x}").into());
    }
    // The reset that this causes can take the answer with it. What counts
    // is what is loaded then.
    write(FLASH_CONTROL, FLASH_LOAD).ok();
    thread::sleep(LAST_BYTES);
    let loaded = read(address)?;
    if loaded != to {
        return Err(format!("{to:#x} was written, and {loaded:#x} is loaded").into());
    }
    Ok(())
}

/// The program that puts back what [`option`] has written, and how often
/// it is started before it counts as failed: one start puts back, and the
/// next ends well because there is nothing left to do. A reset by the
/// watchdog in between costs one more.
const DELIVERED: &str = "delivered";
const STARTS: usize = 20;

/// Where the watchdog is told to wait while a debugger holds the
/// processor, which the chip remembers over resets.
const WAITS_FOR_DEBUGGER: &str = "0xE0044008";
const WATCHDOG_WAITS: u32 = 1 << 12;

/// Puts the three settings of the chip that the runs on request change back
/// to what it is delivered with, also while the watchdog resets it again
/// and again.
fn delivered() -> Result {
    let program = DEVICE.release().join(DELIVERED);
    for _ in 0..STARTS {
        // A help, and no need: the program also got through without.
        write(WAITS_FOR_DEBUGGER, WATCHDOG_WAITS).ok();
        let mut probe = Command::new(DEVICE.runner);
        probe.arg("run").args(DEVICE.machine).arg(&program);
        if probe.stdin(Stdio::null()).output()?.status.success() {
            return Ok(());
        }
    }
    let name = GUARDED.0;
    Err(format!(
        "the settings of the chip are not put back; `cargo xtask board {name}` tries again"
    )
    .into())
}

/// Whether the flash controller refuses to erase page `page` of the first
/// bank because it is protected.
fn refuses(page: u32) -> Result<bool> {
    unlock()?;
    let erase = FLASH_ERASE | page << 3;
    write(FLASH_CONTROL, erase)?;
    write(FLASH_CONTROL, erase | FLASH_START)?;
    let errors = flash_done()?;
    write(FLASH_STATUS, FLASH_ERRORS)?;
    write(FLASH_CONTROL, FLASH_LOCKED)?;
    Ok(errors & FLASH_REFUSED != 0)
}

/// Puts the first stage into the flash and protects it, sees that the chip
/// refuses to erase it and does not refuse the pages in which it keeps its
/// words, and runs the scenario, in which it writes them.
// TESTS: REQ-BOOT-009
fn guarded() -> Result {
    run_scenario(&DEVICE, GUARDED.1, GUARDED.1, Tampering::None)?;
    option(FLASH_GUARDED, FIRST_PAGE)?;
    let name = format!("{} {}", DEVICE.name, GUARDED.0);
    if !refuses(0)? {
        return Err(format!("{name}: the first stage could be erased").into());
    }
    if refuses(1)? || refuses(2)? {
        return Err(format!("{name}: the first stage cannot write its words").into());
    }
    run_scenario(&DEVICE, GUARDED.0, GUARDED.1, Tampering::Guarded)
}

/// What the first stage has the watchdog count down from, in thousandths
/// of a second, before the first feeding, and the register that says it.
/// The chip has it count from 4095, eight times as fast.
const FIRST_FEED: u32 = 4000;
const WATCHDOG_COUNTS: &str = "0x40003008";

/// How long a system that does not feed the watchdog is left to itself,
/// which is longer than that.
const UNFED: Duration = Duration::from_secs(6);

/// Has the chip start its watchdog at reset. A system that does not feed
/// it, and that stops at its first line because no debugger takes it, is
/// then reset, and was not before. The system in which a task feeds it runs
/// as ever. Each is in the flash before: the probe cannot write there while
/// the watchdog resets the chip.
// TESTS: REQ-WDG-003
fn watched() -> Result {
    let (name, fed, unfed) = WATCHED;
    let of_device = format!("{} {name}", DEVICE.name);
    let watch = || option(FLASH_CHOSEN, read(FLASH_CHOSEN)? & !WATCHDOG_BY_SOFTWARE);
    let resets = || -> Result<bool> {
        forget()?;
        write(STOPS_AT, 0)?;
        write(HELD, LET_GO)?;
        thread::sleep(UNFED);
        bitten()
    };
    run_scenario(&DEVICE, unfed, unfed, Tampering::None)?;
    let reset = [&["reset"], DEVICE.machine].concat();
    run(&root(), DEVICE.runner, &reset)?;
    if resets()? {
        return Err(format!("{of_device}: something else has started the watchdog").into());
    }
    watch()?;
    if !resets()? {
        return Err(format!("{of_device}: a system that does not feed was not reset").into());
    }
    let given = read(WATCHDOG_COUNTS)?;
    if given != FIRST_FEED {
        return Err(
            format!("{of_device}: the first stage has left the watchdog at {given}").into(),
        );
    }
    delivered()?;
    run_scenario(&DEVICE, fed, fed, Tampering::None)?;
    watch()?;
    run_scenario(&DEVICE, name, fed, Tampering::Watched)
}

/// Has the chip check the RAM that the system uses. Before, the scenario in
/// which wrong bits are planted must find the one bit not corrected. Then a
/// system runs as ever, and in that scenario one wrong bit is corrected
/// and two in a word halt the system.
// TESTS: REQ-RAM-001
fn corrected() -> Result {
    let (name, planted, ordinary) = CORRECTED;
    if run_scenario(&DEVICE, planted, planted, Tampering::None).is_ok() {
        let name = format!("{} {name}", DEVICE.name);
        return Err(format!("{name}: wrong bits were corrected in RAM that is not checked").into());
    }
    option(FLASH_CHOSEN, read(FLASH_CHOSEN)? & !UNCHECKED)?;
    run_scenario(&DEVICE, ordinary, ordinary, Tampering::None)?;
    run_scenario(&DEVICE, planted, planted, Tampering::None)
}

/// Has the device sleep for a second in its deepest sleep without the
/// debug probe, and reads from it what it has left about that: the ticks
/// that the kernel's clock has counted, which must be a second, and those
/// of a timer of the same crystal that Stop 2 stops, which must be none.
/// One of a hundred is let pass.
fn alone() -> Result {
    let program = DEVICE.release().join(ALONE);
    let download = [&["download"], DEVICE.machine, &[path_str(&program)?]].concat();
    run(&root(), DEVICE.runner, &download)?;
    forget()?;
    run(
        &root(),
        DEVICE.runner,
        &[&["reset"], DEVICE.machine].concat(),
    )?;
    write(STOPS_AT, 0)?;
    write(HELD, LET_GO)?;
    thread::sleep(LEFT_ALONE);
    let words = DEVICE.laid_out().words();
    let slept = read(&format!("{words:#x}"))?;
    let both = read(&format!("{:#x}", words.saturating_add(4)))?;
    let (watchdogs, counted) = (both >> 16, both & 0xFFFF);
    let second = DEVICE.laid_out().machine.clock_hz;
    let some = second / 100;
    let name = format!("{} {ALONE}", DEVICE.name);
    if !(second..=second.saturating_add(some)).contains(&slept) {
        return Err(format!("{name}: {slept} ticks asleep, not a second").into());
    }
    if counted > some {
        return Err(format!("{name}: a timer that Stop 2 stops counted {counted} ticks").into());
    }
    if !(900..=1100).contains(&watchdogs) {
        return Err(format!("{name}: the watchdog's clock counted {watchdogs} ms").into());
    }
    println!("{name}: as expected");
    Ok(())
}

/// The debug probe, told to start the first stage of `system`, the one
/// of `scenario`, once all of it is in the flash of the device.
pub fn probe(scenario: &str, system: &Loaded, tampering: Tampering) -> Result<Command> {
    if tampering != Tampering::Watched {
        flash(scenario, system)?;
    }
    forget()?;
    if tampering == Tampering::Cut {
        cut()?;
        forget()?;
    }
    let mut probe = Command::new(DEVICE.runner);
    // A fault is the kernel's to deal with, not the probe's.
    probe
        .arg("run")
        .args(DEVICE.machine)
        .arg("--no-catch-hardfault");
    // What is there already cannot be written again, and need not be.
    if matches!(tampering, Tampering::Guarded | Tampering::Watched) {
        probe.arg("--preverify");
    }
    // The scenario of an update resets the device between its systems,
    // and goes on after each reset.
    if scenario == layout::UPDATE.0 {
        probe.arg("--no-catch-reset");
    }
    probe.arg(&system.first).stdin(Stdio::null());
    Ok(probe)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn what_the_uart_sent_is_taken_from_every_start() {
        let all = b"\xffuart\none\ntwo\n\x00\xfeuart\nthree\n";
        assert_eq!(marked(all), b"one\ntwo\nthree\n");
        assert_eq!(marked(b"noise only"), b"");
        assert_eq!(marked(b"\x80uart\nlast"), b"last");
    }

    #[test]
    fn two_texts_laid_into_each_other_are_told_from_others() {
        assert!(merged(b"a1b2c", b"abc", b"12"));
        assert!(merged(b"12abc", b"abc", b"12"));
        assert!(merged(b"abc", b"abc", b""));
        assert!(merged(b"aab", b"ab", b"a"));
        assert!(!merged(b"a2b1c", b"abc", b"12"));
        assert!(!merged(b"acb12", b"abc", b"12"));
        assert!(!merged(b"a1b2", b"abc", b"12"));
        assert!(!merged(b"a1b2cc", b"abc", b"12"));
        assert!(!merged(b"abd", b"abc", b""));
    }

    #[test]
    fn a_hex_file_says_where_each_byte_goes() {
        // The example of the format's description: sixteen bytes at
        // 0x0100, here in the upper half 0x0800.
        let bytes = [
            0x21, 0x46, 0x01, 0x36, 0x01, 0x21, 0x47, 0x01, 0x36, 0x00, 0x7E, 0xFE, 0x09, 0xD2,
            0x19, 0x01,
        ];
        let file = hex(&[(0x0800_0100, bytes.to_vec())]);
        let lines: Vec<_> = file.lines().collect();
        assert_eq!(
            lines,
            [
                ":020000040800F2",
                ":10010000214601360121470136007EFE09D2190140",
                ":00000001FF",
            ]
        );
    }

    #[test]
    fn a_record_ends_where_the_upper_half_of_its_address_does() {
        let file = hex(&[(0x0800_FFFE, vec![1, 2, 3])]);
        let lines: Vec<_> = file.lines().collect();
        assert_eq!(
            lines,
            [
                ":020000040800F2",
                ":02FFFE000102FE",
                ":020000040801F1",
                ":0100000003FC",
                ":00000001FF",
            ]
        );
    }
}
