//! The device: a board on the desk, which a debug probe reaches.
//!
//! `cargo xtask board` puts a scenario into the flash of the device, lets
//! it run from its first stage, and compares what it prints, through the
//! probe, with what the emulated machines must print. It is no part of
//! `ci`, which must pass where no board is.

use std::fs;
use std::process::{Command, Stdio};
use std::time::Duration;

use crate::assurance::pinned;
use crate::{
    Board, Loaded, Result, Tampering, beside, build_board, bytes_of, capture, path_str, regions,
    root, run, run_scenario,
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

/// The scenarios that run on the device: those that use none of its
/// devices, for which no driver is written yet.
const ON_DEVICE: &[&str] = &[
    "schedule",
    "faults",
    "isolation",
    "ipc",
    "notify",
    "supervisor",
    "budget",
    "timeout",
    "image",
    "check",
    "selftest",
];

/// Runs on the device every scenario that it can run, or `scenario`.
pub fn check(scenario: Option<&str>) -> Result {
    let chosen = ON_DEVICE
        .iter()
        .filter(|name| scenario.is_none_or(|one| one == **name));
    let chosen: Vec<_> = chosen.collect();
    if chosen.is_empty() {
        return Err(format!("the {} runs: {}", DEVICE.name, ON_DEVICE.join(", ")).into());
    }
    let (version, tool) = (pinned(TOOL)?, DEVICE.runner);
    let installed = capture(&root(), tool, &["--version"])?;
    if version.is_empty() || !installed.contains(&version) {
        let installed = installed.trim();
        return Err(format!("{tool} is to be {version}, and is {installed}").into());
    }
    build_board(&DEVICE)?;
    for scenario in chosen {
        run_scenario(&DEVICE, scenario, scenario, Tampering::None)?;
    }
    Ok(())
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
/// its signature, and zero for the words that the first stage keeps and
/// for those that a system leaves it, which erased flash would not read
/// as.
fn flash(scenario: &str, system: &Loaded) -> Result {
    let (board, laid_out) = (&DEVICE, DEVICE.laid_out());
    let mut pieces = vec![
        (laid_out.kept(), vec![0; 16]),
        (laid_out.words(), vec![0; 16]),
        (system.list.1, fs::read(&system.list.0)?),
    ];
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

/// The debug probe, told to start the first stage of `system`, the one
/// of `scenario`, once all of it is in the flash of the device.
pub fn probe(scenario: &str, system: &Loaded) -> Result<Command> {
    flash(scenario, system)?;
    let mut probe = Command::new(DEVICE.runner);
    // A fault is the kernel's to deal with, not the probe's.
    probe
        .arg("run")
        .args(DEVICE.machine)
        .arg("--no-catch-hardfault")
        .arg(&system.first)
        .stdin(Stdio::null());
    Ok(probe)
}

#[cfg(test)]
mod tests {
    use super::*;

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
