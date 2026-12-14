//! Turns the description of a system (`system.toml`) into the tables the
//! kernel is built with, and into the memory that the kernel and each task
//! are linked into.
//!
//! A board's build script gives [`System::new`] the description and the
//! [`Machine`]. The description lists the tasks:
//!
//! ```toml
//! version = 3         # the version of the system, which is part of what
//!                     # is signed: a newer release has a greater number;
//!                     # 1 if left out
//! check = { every = 100000, bytes = 512 }
//!                     # that often, in microseconds, the kernel checks
//!                     # again what it keeps and the next bytes of the
//!                     # images, no more than so many, while nothing else
//!                     # can run; or left out: then the images are checked
//!                     # when the system starts, and what the kernel keeps
//!                     # when it is used
//!
//! [[task]]
//! name = "measure"    # the task's name: that of its program
//! priority = 0        # 0 is the most urgent
//! criticality = 1     # a larger number is more critical
//! stack = 1024        # bytes of RAM for its stack; a power of two
//! code = 4096         # bytes of flash for its code and constants; a power of two
//! data = 256          # bytes of RAM for its variables; a power of two, or left out
//! sends = ["store"]   # the tasks it may send messages to, or left out
//! notifies = [{ task = "store", bits = 0b11 }]
//!                     # the tasks it may notify, each with the notifications
//!                     # it may set for it (one bit each), or left out
//! fault = { task = "watch", bits = 0b1 }
//!                     # what a fault of the task means: "stop", only the
//!                     # task stops (so if left out); "halt", the system
//!                     # goes to its safe state; or the task that
//!                     # supervises it, which is notified so and may
//!                     # restart it
//! devices = [{ device = "uart", bits = 0b100 }]
//!                     # the devices of the machine that are its own, each
//!                     # with the notification that its interrupt sets (left
//!                     # out for a device without one), or left out
//! latency = 500       # the longest that waking the processor may take
//!                     # while the task waits for a message, in
//!                     # microseconds, or left out: then any time will do
//! budget = { time = 300, period = 10000 }
//!                     # how long the task may run in every period, both in
//!                     # microseconds, or left out: then as long as it is
//!                     # the most urgent task that can run
//! ```
//!
//! Every task is a program of its own. It gets its stack and its data at
//! the top of the RAM and its code at the top of the flash; the kernel gets
//! what is left of both. A task also gets the registers of its devices,
//! and the interrupt of each belongs to it. A region is a power of two in size and aligned to
//! its size, which every supported memory protection unit can express
//! exactly. While a task waits for a message, the machine sleeps only as
//! deep as all of its devices keep working and as waking takes no longer
//! than its `latency`. The tables are printed as Rust source ([`System`] implements
//! `Display`) for the kernel's image to include, and each [`Link`] as the
//! memory part of a linker script.
//!
//! The generator runs on the development machine and is not proven. What it
//! produces is checked by the proven validator (`dertos_core::config`), here
//! and again when the system boots; the generator adds the reason when it
//! refuses a description (ADR 0011).

#![allow(
    clippy::arithmetic_side_effects,
    reason = "Runs while building. The sums are of addresses inside the memory, which is checked to lie in the address space; overflow checks are on all the same"
)]

use std::fmt::{self, Display, Formatter};

pub mod release;

use dertos_core::checksum::checksum;
use dertos_core::config::{
    Access, Budget, Channel, Interrupt, OnFault, Owner, Region, Signal, SleepState, TaskConfig,
    validate,
};
use serde::Deserialize;

/// The smallest stack a task may have, in bytes: room for the registers
/// that a trap saves on it, on every architecture, with as much to spare.
pub const MIN_STACK: u32 = 256;

/// The smallest region a task may have for its code or its data, in bytes:
/// the smallest that every supported memory protection unit can express.
pub const MIN_REGION: u32 = 32;

/// A range of memory.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Memory {
    /// The first address.
    pub base: u32,
    /// The number of bytes.
    pub size: u32,
}

/// The memory that one program is linked into. Printed, it is the `MEMORY`
/// command of a linker script.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Link {
    /// For code and constants.
    pub flash: Memory,
    /// For variables; for the kernel, also its stack. Empty for a task
    /// without variables.
    pub ram: Memory,
}

impl Display for Link {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        let Self { flash, ram } = self;
        writeln!(f, "MEMORY\n{{")?;
        writeln!(
            f,
            "  FLASH (rx) : ORIGIN = {:#010x}, LENGTH = {:#x}",
            flash.base, flash.size
        )?;
        writeln!(
            f,
            "  RAM (rw) : ORIGIN = {:#010x}, LENGTH = {:#x}",
            ram.base, ram.size
        )?;
        writeln!(f, "}}")
    }
}

/// A device of the machine that a task can be given.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Device {
    /// The name under which the description of a system gives it to a task.
    pub name: &'static str,
    /// Where its registers lie: a power of two of at least 32 bytes, at a
    /// multiple of its size, outside the RAM and the flash.
    pub registers: Memory,
    /// The interrupt line that it raises, if it has one.
    pub line: Option<u32>,
    /// How deep the machine may sleep with the device still working: the
    /// number of the deepest such sleep state, or 0 if it works in none.
    pub depth: usize,
}

/// What the generator has to know of a machine.
#[derive(Clone, Copy, Debug)]
pub struct Machine<'a> {
    /// Its flash: for code and constants.
    pub flash: Memory,
    /// Its RAM.
    pub ram: Memory,
    /// The rate of the kernel's clock, in Hz.
    pub clock_hz: u32,
    /// The devices that tasks can be given.
    pub devices: &'a [Device],
    /// How long the processor takes to wake from each of its sleep states,
    /// in microseconds. From the lightest state, number 1, to the deepest;
    /// none wakes faster than a lighter one.
    pub sleeps: &'a [u32],
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Description {
    version: Option<u32>,
    check: Option<CheckDescription>,
    #[serde(default, rename = "task")]
    tasks: Vec<TaskDescription>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct CheckDescription {
    every: u64,
    bytes: u32,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct TaskDescription {
    name: String,
    priority: u8,
    criticality: u8,
    stack: u32,
    code: u32,
    #[serde(default)]
    data: u32,
    #[serde(default)]
    sends: Vec<String>,
    #[serde(default)]
    notifies: Vec<SignalDescription>,
    #[serde(default)]
    devices: Vec<DeviceDescription>,
    #[serde(default)]
    fault: FaultDescription,
    latency: Option<u32>,
    budget: Option<BudgetDescription>,
}

/// How long a task may run in every period, both in microseconds.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct BudgetDescription {
    time: u32,
    period: u32,
}

/// What a fault of a task means: `"stop"`, `"halt"`, or its supervisor and
/// the notifications that the supervisor gets.
#[derive(Deserialize)]
#[serde(untagged)]
enum FaultDescription {
    Named(String),
    Report(SignalDescription),
}

impl Default for FaultDescription {
    fn default() -> Self {
        Self::Named("stop".to_owned())
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct DeviceDescription {
    device: String,
    #[serde(default)]
    bits: u32,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct SignalDescription {
    task: String,
    bits: u32,
}

/// A system laid out in memory.
pub struct System {
    /// The task table.
    pub tasks: Vec<TaskConfig>,
    /// The region table: the kernel's RAM and the kernel's flash; then the
    /// stack of each task; then the code of each task; then the data of
    /// each task that has any; then the registers of each device that a
    /// task has.
    pub regions: Vec<Region>,
    /// The channel table: who may send messages to whom.
    pub channels: Vec<Channel>,
    /// The signal table: who may notify whom, and with what.
    pub signals: Vec<Signal>,
    /// The interrupt table: which interrupt belongs to whom, and the
    /// notification that it sets.
    pub interrupts: Vec<Interrupt>,
    /// The sleep table: how long waking takes from each sleep state of the
    /// machine, in clock ticks.
    pub sleeps: Vec<SleepState>,
    /// If the system is checked again while it runs, a part at a time: the
    /// longest time from one part to the next, in clock ticks, and the most
    /// bytes of an image that are one.
    pub check: Option<(u64, u32)>,
    /// The version of the system, which the list of its images carries
    /// (ADR 0030).
    pub version: u32,
    /// The name of each task.
    pub names: Vec<String>,
    /// What each task is linked into.
    pub links: Vec<Link>,
    /// What the kernel is linked into: the flash and the RAM that the tasks
    /// leave.
    pub kernel: Link,
}

impl System {
    /// Reads a description and lays the system out in the flash and the
    /// RAM of `machine`, with those of its devices that the description
    /// gives to tasks.
    ///
    /// Returns the reason if the description cannot become a system.
    // IMPLEMENTS: REQ-CFG-005
    // IMPLEMENTS: REQ-CFG-008
    // IMPLEMENTS: REQ-CFG-011
    // IMPLEMENTS: REQ-CFG-013
    // IMPLEMENTS: REQ-CFG-014
    pub fn new(description: &str, machine: &Machine) -> Result<Self, String> {
        let Machine {
            flash,
            ram,
            clock_hz,
            devices,
            sleeps,
        } = *machine;
        let description: Description = toml::from_str(description).map_err(|e| e.to_string())?;
        let described = &description.tasks;
        if !sleeps.is_sorted() {
            return Err("a sleep state of the machine wakes faster than a lighter one".to_owned());
        }
        let (mut channels, mut signals) = (vec![], vec![]);
        let (mut policies, mut depths, mut budgets) = (vec![], vec![], vec![]);
        // A whole number of ticks, and no fewer than the time takes.
        let ticks = |micros: u32| (u64::from(micros) * u64::from(clock_hz)).div_ceil(1_000_000);
        // The devices that tasks have, each with its task.
        let mut owned: Vec<(usize, &Device)> = vec![];
        let mut interrupts = vec![];
        for (tid, task) in described.iter().enumerate() {
            check(task)?;
            if described
                .iter()
                .filter(|other| other.name == task.name)
                .count()
                > 1
            {
                return Err(format!("two tasks are called `{}`", task.name));
            }
            if let Some(other) = described.iter().find(|other| !yields(task, other)) {
                return Err(format!(
                    "task `{}` is less critical than task `{}` but more urgent",
                    task.name, other.name
                ));
            }
            for receiver in &task.sends {
                let refuse =
                    |why| Err(format!("task `{}` sends to `{receiver}`, {why}", task.name));
                let Some(to) = described.iter().position(|other| other.name == *receiver) else {
                    return refuse("which is not a task of this system");
                };
                if described[to].priority >= task.priority {
                    return refuse("which is not more urgent");
                }
                channels.push(Channel { from: tid, to });
            }
            for (index, signal) in task.notifies.iter().enumerate() {
                let (receiver, bits) = (&signal.task, signal.bits);
                let refuse =
                    |why| Err(format!("task `{}` notifies `{receiver}`, {why}", task.name));
                let Some(to) = described.iter().position(|other| other.name == *receiver) else {
                    return refuse("which is not a task of this system");
                };
                if bits == 0 {
                    return refuse("but with no notification");
                }
                if task.notifies[..index]
                    .iter()
                    .any(|other| other.task == *receiver)
                {
                    return refuse("which it has named before");
                }
                signals.push(Signal {
                    from: tid,
                    to,
                    bits,
                });
            }
            policies.push(policy(described, task)?);
            // While the task waits for a message, waking takes no longer
            // than it says, and every device of its own keeps working.
            let brief = |wake: &&u32| task.latency.is_none_or(|longest| **wake <= longest);
            let mut depth = sleeps.iter().take_while(brief).count();
            for given in &task.devices {
                let (name, bits) = (&given.device, given.bits);
                let refuse = |why| Err(format!("task `{}` has device `{name}`, {why}", task.name));
                let Some(device) = devices.iter().find(|device| device.name == name) else {
                    return refuse("which is not a device of this machine");
                };
                if owned.iter().any(|(_, other)| other.name == name) {
                    return refuse("which a task has already");
                }
                if !suits(device.registers, flash, ram) {
                    return refuse("whose registers no task can be given");
                }
                match device.line {
                    None if bits != 0 => return refuse("which has no interrupt to notify of"),
                    Some(_) if bits == 0 => {
                        return refuse("but no notification for its interrupt");
                    }
                    Some(line) if owned.iter().any(|(_, other)| other.line == Some(line)) => {
                        return refuse("whose interrupt is that of another device");
                    }
                    Some(line) => interrupts.push(Interrupt {
                        line,
                        owner: tid,
                        bits,
                    }),
                    None => {}
                }
                depth = depth.min(device.depth);
                owned.push((tid, device));
            }
            depths.push(depth);
            budgets.push(match &task.budget {
                Some(budget) if budget.time == 0 => {
                    return Err(format!("task `{}` has a budget of no time", task.name));
                }
                Some(budget) if budget.time > budget.period => {
                    let name = &task.name;
                    return Err(format!("task `{name}` has a budget longer than its period"));
                }
                Some(budget) => Some(Budget {
                    ticks: ticks(budget.time),
                    period: ticks(budget.period),
                }),
                None => None,
            });
        }
        for (name, memory) in [("RAM", ram), ("flash", flash)] {
            let end = u64::from(memory.base) + u64::from(memory.size);
            if memory.size == 0 || end > 1 << 32 {
                return Err(format!(
                    "the {name} is empty or lies outside the address space"
                ));
            }
        }

        // Each part of each task is taken from the top of the RAM or of the
        // flash; the kernel keeps what is left of both.
        let mut kernel = Link { flash, ram };
        let mut place = |pool: fn(&mut Link) -> &mut Memory, size, part: &str, name: &str| {
            carve(pool(&mut kernel), size)
                .ok_or_else(|| format!("the {part} of task `{name}` does not fit"))
        };
        let (mut stacks, mut code, mut data) = (vec![], vec![], vec![]);
        for task in described {
            stacks.push(place(
                |kernel| &mut kernel.ram,
                task.stack,
                "stack",
                &task.name,
            )?);
        }
        for task in described {
            code.push(place(
                |kernel| &mut kernel.flash,
                task.code,
                "code",
                &task.name,
            )?);
        }
        for task in described {
            data.push(match task.data {
                0 => None,
                size => Some(place(|kernel| &mut kernel.ram, size, "data", &task.name)?),
            });
        }

        let region = |owner, memory: Memory, access| Region {
            owner,
            base: memory.base,
            size: memory.size,
            access,
            shared: false,
        };
        let of_tasks = |parts: &[Option<Memory>], access| {
            let owned = parts.iter().enumerate();
            let regions =
                owned.filter_map(|(tid, part)| Some(region(Owner::Task(tid), (*part)?, access)));
            regions.collect::<Vec<_>>()
        };
        let all = |parts: &[Memory]| parts.iter().copied().map(Some).collect::<Vec<_>>();
        let mut regions = vec![
            region(Owner::Kernel, kernel.ram, Access::ReadWrite),
            region(Owner::Kernel, kernel.flash, Access::ReadExecute),
        ];
        let first_stack = regions.len();
        regions.extend(of_tasks(&all(&stacks), Access::ReadWrite));
        regions.extend(of_tasks(&all(&code), Access::ReadExecute));
        regions.extend(of_tasks(&data, Access::ReadWrite));
        for (tid, device) in owned {
            regions.push(region(
                Owner::Task(tid),
                device.registers,
                Access::ReadWrite,
            ));
        }

        let entries = described.iter().zip(first_stack..);
        let tasks: Vec<_> = (entries.zip(policies).zip(depths).zip(budgets))
            .map(|((((task, stack), on_fault), depth), budget)| TaskConfig {
                priority: task.priority,
                criticality: task.criticality,
                stack,
                on_fault,
                depth,
                budget,
            })
            .collect();
        let state = |wake: &u32| SleepState { wake: ticks(*wake) };
        // A whole number of ticks, and no more than the time takes: a part
        // is never checked later than described.
        let check = match description.check {
            Some(CheckDescription { every, bytes }) => {
                let ticks = every.saturating_mul(u64::from(clock_hz)) / 1_000_000;
                if ticks == 0 {
                    return Err("the time between two checks is less than a tick".to_owned());
                }
                if bytes == 0 {
                    return Err("a check of no bytes never comes to an end".to_owned());
                }
                Some((ticks, bytes))
            }
            None => None,
        };
        assert!(
            validate(&tasks, &regions, &channels),
            "dertos-config made tables that the validator refuses"
        );
        let none = Memory { base: 0, size: 0 };
        let links = code.iter().zip(&data);
        Ok(Self {
            tasks,
            regions,
            channels,
            signals,
            interrupts,
            sleeps: sleeps.iter().map(state).collect(),
            check,
            version: description.version.unwrap_or(1),
            names: described.iter().map(|task| task.name.clone()).collect(),
            links: links
                .map(|(flash, ram)| Link {
                    flash: *flash,
                    ram: ram.unwrap_or(none),
                })
                .collect(),
            kernel,
        })
    }
}

/// The trailer of the code region that holds `image`: what the build
/// writes into the last two words of the region, and the kernel checks
/// before a task runs. It is the number of bytes of the image and their
/// checksum, each with its least significant byte first (ADR 0022).
///
/// Returns the reason if `image` cannot be an image.
// IMPLEMENTS: REQ-IMG-003
pub fn trailer(image: &[u8]) -> Result<[u8; 8], String> {
    let length = u32::try_from(image.len()).map_err(|_| "an image is shorter than 4 GiB")?;
    if length == 0 {
        return Err("an image has at least one byte".into());
    }
    let [l0, l1, l2, l3] = length.to_le_bytes();
    let [s0, s1, s2, s3] = checksum(image).to_le_bytes();
    Ok([l0, l1, l2, l3, s0, s1, s2, s3])
}

/// The names of the tasks in a description, in the order of the task table.
pub fn names(description: &str) -> Result<Vec<String>, String> {
    let description: Description = toml::from_str(description).map_err(|e| e.to_string())?;
    let tasks = description.tasks.into_iter();
    Ok(tasks.map(|task| task.name).collect())
}

/// What a fault of `task` means, as its description says. Refuses what
/// could stop or restart a task that is more critical than it.
// IMPLEMENTS: REQ-CFG-010
fn policy(described: &[TaskDescription], task: &TaskDescription) -> Result<OnFault, String> {
    let name = &task.name;
    match &task.fault {
        FaultDescription::Named(fault) if fault == "stop" => Ok(OnFault::Stop),
        FaultDescription::Named(fault) if fault == "halt" => {
            match described
                .iter()
                .find(|other| other.criticality > task.criticality)
            {
                Some(other) => Err(format!(
                    "a fault of task `{name}` halts the system, but task `{}` is more critical",
                    other.name
                )),
                None => Ok(OnFault::Halt),
            }
        }
        FaultDescription::Named(fault) => Err(format!(
            "a fault of task `{name}` means `{fault}`, which is neither `stop` nor `halt`"
        )),
        FaultDescription::Report(SignalDescription {
            task: supervisor,
            bits,
        }) => {
            let refuse = |why| {
                Err(format!(
                    "task `{name}` is supervised by `{supervisor}`, {why}"
                ))
            };
            let Some(to) = described.iter().position(|other| other.name == *supervisor) else {
                return refuse("which is not a task of this system");
            };
            if described[to].criticality < task.criticality {
                return refuse("which is less critical");
            }
            if *bits == 0 {
                return refuse("but with no notification");
            }
            Ok(OnFault::Report { to, bits: *bits })
        }
    }
}

/// Whether a task can be given `registers` as a region: a power of two of
/// at least 32 bytes, at a multiple of its size, inside the address space
/// and outside the flash and the RAM.
fn suits(registers: Memory, flash: Memory, ram: Memory) -> bool {
    let span = |memory: Memory| {
        let base = u64::from(memory.base);
        base..base + u64::from(memory.size)
    };
    let apart = |memory: Memory| {
        span(registers).end <= span(memory).start || span(memory).end <= span(registers).start
    };
    let Memory { base, size } = registers;
    size.is_power_of_two()
        && size >= 32
        && base.is_multiple_of(size)
        && span(registers).end <= 1 << 32
        && apart(flash)
        && apart(ram)
}

/// Takes `size` bytes from the top of `pool`, at a multiple of `size`.
/// Returns where they lie, or `None` if that would leave nothing of the
/// pool.
fn carve(pool: &mut Memory, size: u32) -> Option<Memory> {
    let step = u64::from(size);
    let top = u64::from(pool.base) + u64::from(pool.size);
    let base = top.checked_sub(step)? / step * step;
    let left = base
        .checked_sub(u64::from(pool.base))
        .filter(|left| *left > 0)?;
    pool.size = u32::try_from(left).ok()?;
    Some(Memory {
        base: u32::try_from(base).ok()?,
        size,
    })
}

/// What can be said about a task on its own.
fn check(task: &TaskDescription) -> Result<(), String> {
    let name = &task.name;
    let mut letters = name.chars();
    let starts_well = letters
        .next()
        .is_some_and(|c| c == '_' || c.is_ascii_alphabetic());
    if !starts_well || !letters.all(|c| c == '_' || c.is_ascii_alphanumeric()) {
        return Err(format!("`{name}` is not the name of a task"));
    }
    let sized = |size: u32, least| size.is_power_of_two() && size >= least;
    let refuse = |part, size, least| {
        Err(format!(
            "the {part} of task `{name}` has {size} bytes; it must be a power of two, at least {least}"
        ))
    };
    if !sized(task.stack, MIN_STACK) {
        return refuse("stack", task.stack, MIN_STACK);
    }
    if !sized(task.code, MIN_REGION) {
        return refuse("code", task.code, MIN_REGION);
    }
    if task.data != 0 && !sized(task.data, MIN_REGION) {
        return refuse("data", task.data, MIN_REGION);
    }
    Ok(())
}

/// Whether `a` is no more urgent than `b`, if `b` is more critical.
fn yields(a: &TaskDescription, b: &TaskDescription) -> bool {
    a.criticality >= b.criticality || a.priority >= b.priority
}

/// The tables as Rust source, for the kernel's image to include.
impl Display for System {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        writeln!(f, "// Generated by dertos-config. Do not edit.")?;
        writeln!(
            f,
            "use dertos_kernel::config::{{\n    Access, Channel, Interrupt, OnFault, Owner, Region, Signal, SleepState, TaskConfig,\n}};"
        )?;

        writeln!(f, "\nconst TASKS: [TaskConfig; {}] = [", self.tasks.len())?;
        for task in &self.tasks {
            let TaskConfig {
                priority,
                criticality,
                stack,
                on_fault,
                depth,
                budget,
            } = task;
            let budget = match budget {
                Some(Budget { ticks, period }) => {
                    // By its whole name: most systems have no budget, and
                    // would import the name in vain.
                    format!(
                        "Some(dertos_kernel::config::Budget {{ ticks: {ticks}, period: {period} }})"
                    )
                }
                None => "None".to_owned(),
            };
            let on_fault = match on_fault {
                OnFault::Stop => "OnFault::Stop".to_owned(),
                OnFault::Halt => "OnFault::Halt".to_owned(),
                OnFault::Report { to, bits } => {
                    format!("OnFault::Report {{ to: {to}, bits: {bits:#x} }}")
                }
            };
            writeln!(
                f,
                "    TaskConfig {{ priority: {priority}, criticality: {criticality}, stack: {stack}, on_fault: {on_fault}, depth: {depth}, budget: {budget} }},"
            )?;
        }
        writeln!(f, "];")?;

        writeln!(f, "\nconst REGIONS: [Region; {}] = [", self.regions.len())?;
        for region in &self.regions {
            let owner = match region.owner {
                Owner::Kernel => "Owner::Kernel".into(),
                Owner::Task(tid) => format!("Owner::Task({tid})"),
            };
            let access = match region.access {
                Access::ReadOnly => "ReadOnly",
                Access::ReadWrite => "ReadWrite",
                Access::ReadExecute => "ReadExecute",
            };
            let Region {
                base, size, shared, ..
            } = region;
            writeln!(
                f,
                "    Region {{ owner: {owner}, base: {base:#010x}, size: {size:#x}, access: Access::{access}, shared: {shared} }},"
            )?;
        }
        writeln!(f, "];")?;

        writeln!(
            f,
            "\nconst CHANNELS: [Channel; {}] = [",
            self.channels.len()
        )?;
        for Channel { from, to } in &self.channels {
            writeln!(f, "    Channel {{ from: {from}, to: {to} }},")?;
        }
        writeln!(f, "];")?;

        writeln!(f, "\nconst SIGNALS: [Signal; {}] = [", self.signals.len())?;
        for Signal { from, to, bits } in &self.signals {
            writeln!(
                f,
                "    Signal {{ from: {from}, to: {to}, bits: {bits:#x} }},"
            )?;
        }
        writeln!(f, "];")?;

        writeln!(
            f,
            "\nconst INTERRUPTS: [Interrupt; {}] = [",
            self.interrupts.len()
        )?;
        for Interrupt { line, owner, bits } in &self.interrupts {
            writeln!(
                f,
                "    Interrupt {{ line: {line}, owner: {owner}, bits: {bits:#x} }},"
            )?;
        }
        writeln!(f, "];")?;

        writeln!(f, "\nconst SLEEPS: [SleepState; {}] = [", self.sleeps.len())?;
        for SleepState { wake } in &self.sleeps {
            writeln!(f, "    SleepState {{ wake: {wake} }},")?;
        }
        writeln!(f, "];")?;

        let check = match self.check {
            Some((every, bytes)) => {
                format!("dertos_kernel::Check {{ every: {every}, bytes: {bytes} }}")
            }
            None => "dertos_kernel::NEVER".to_owned(),
        };
        writeln!(f, "\nconst CHECK: dertos_kernel::Check = {check};")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const RAM: Memory = Memory {
        base: 0x2000_0000,
        size: 0x1_0000,
    };

    const FLASH: Memory = Memory {
        base: 0x0800_0000,
        size: 0x2_0000,
    };

    /// A device with an interrupt, one without, one with the interrupt of
    /// the first, and two whose registers no task can be given: they lie in
    /// the RAM, or at no multiple of their size.
    /// The first works in the two lighter sleep states of the machine and
    /// the second in the lightest; the others in all.
    const DEVICES: [Device; 5] = [
        device("uart", 0x4000_4000, 0x1000, Some(5), 2),
        device("gpio", 0x4001_0000, 0x20, None, 1),
        device("spare", 0x4000_5000, 0x1000, Some(5), 3),
        device("buried", 0x2000_8000, 0x100, None, 3),
        device("askew", 0x4002_0010, 0x20, None, 3),
    ];

    /// How long waking takes from the three sleep states of the machine,
    /// in microseconds.
    const SLEEPS: [u32; 3] = [5, 100, 2000];

    const fn device(
        name: &'static str,
        base: u32,
        size: u32,
        line: Option<u32>,
        depth: usize,
    ) -> Device {
        Device {
            name,
            registers: Memory { base, size },
            line,
            depth,
        }
    }

    /// A machine whose clock makes three ticks in two microseconds.
    const fn machine(flash: Memory, ram: Memory) -> Machine<'static> {
        Machine {
            flash,
            ram,
            clock_hz: 1_500_000,
            devices: &DEVICES,
            sleeps: &SLEEPS,
        }
    }

    fn laid_out(description: &str, ram: Memory) -> Result<System, String> {
        System::new(description, &machine(FLASH, ram))
    }

    /// A task with 1024 bytes of code and no data.
    fn task(name: &str, priority: u8, criticality: u8, stack: u32) -> String {
        format!(
            "[[task]]\nname = \"{name}\"\npriority = {priority}\ncriticality = {criticality}\nstack = {stack}\ncode = 1024\n"
        )
    }

    fn reason(description: &str, ram: Memory) -> String {
        laid_out(description, ram)
            .err()
            .expect("the description is refused")
    }

    /// Where each region lies, whose it is and what it allows.
    fn layout(system: &System) -> Vec<(Option<usize>, u32, u32, &'static str)> {
        let describe = |region: &Region| {
            let owner = match region.owner {
                Owner::Kernel => None,
                Owner::Task(tid) => Some(tid),
            };
            let access = match region.access {
                Access::ReadOnly => "read",
                Access::ReadWrite => "write",
                Access::ReadExecute => "execute",
            };
            assert!(!region.shared);
            (owner, region.base, region.size, access)
        };
        system.regions.iter().map(describe).collect()
    }

    const fn memory(base: u32, size: u32) -> Memory {
        Memory { base, size }
    }

    // TESTS: REQ-CFG-005
    #[test]
    fn tasks_lie_at_the_top_of_ram_and_flash_and_the_kernel_gets_the_rest() {
        let description = task("measure", 0, 1, 1024) + &task("report", 1, 0, 256) + "data = 512\n";
        let system = laid_out(&description, RAM).unwrap();

        let expected = [
            (None, 0x2000_0000, 0xF800, "write"),
            (None, 0x0800_0000, 0x1_F800, "execute"),
            (Some(0), 0x2000_FC00, 0x400, "write"),
            (Some(1), 0x2000_FB00, 0x100, "write"),
            (Some(0), 0x0801_FC00, 0x400, "execute"),
            (Some(1), 0x0801_F800, 0x400, "execute"),
            (Some(1), 0x2000_F800, 0x200, "write"),
        ];
        assert_eq!(layout(&system), expected);

        let kernel = Link {
            flash: memory(0x0800_0000, 0x1_F800),
            ram: memory(0x2000_0000, 0xF800),
        };
        assert_eq!(system.kernel, kernel);
        let measure = Link {
            flash: memory(0x0801_FC00, 0x400),
            ram: memory(0, 0),
        };
        let report = Link {
            flash: memory(0x0801_F800, 0x400),
            ram: memory(0x2000_F800, 0x200),
        };
        assert_eq!(system.links, [measure, report]);
        assert_eq!(system.names, ["measure", "report"]);
        assert_eq!(names(&description).unwrap(), ["measure", "report"]);

        let tasks = system.tasks.iter();
        let tasks: Vec<_> = tasks
            .map(|t| (t.priority, t.criticality, t.stack))
            .collect();
        assert_eq!(tasks, [(0, 1, 2), (1, 0, 3)]);
        assert!(validate(&system.tasks, &system.regions, &system.channels));
    }

    // TESTS: REQ-CFG-005
    #[test]
    fn a_task_names_the_tasks_it_sends_to() {
        let client = |sends: &str| task("client", 2, 0, 256) + &format!("sends = {sends}\n");
        let servers = task("store", 0, 1, 256) + &task("clock", 1, 0, 256);
        let system = laid_out(&(servers.clone() + &client(r#"["clock", "store"]"#)), RAM).unwrap();
        let channels = system
            .channels
            .iter()
            .map(|channel| (channel.from, channel.to));
        assert_eq!(channels.collect::<Vec<_>>(), [(2, 1), (2, 0)]);
        assert!(validate(&system.tasks, &system.regions, &system.channels));
        assert!(
            laid_out(&(servers.clone() + &client("[]")), RAM)
                .unwrap()
                .channels
                .is_empty()
        );

        let refused = |description: String| reason(&description, RAM);
        assert_eq!(
            refused(servers.clone() + &client(r#"["nobody"]"#)),
            "task `client` sends to `nobody`, which is not a task of this system"
        );
        assert_eq!(
            refused(servers.clone() + &client(r#"["client"]"#)),
            "task `client` sends to `client`, which is not more urgent"
        );
        // A more critical client cannot wait for a less critical task:
        // that one would have to be more urgent.
        let critical = client(r#"["clock"]"#).replace("criticality = 0", "criticality = 1");
        assert_eq!(
            refused(servers + &critical),
            "task `clock` is less critical than task `client` but more urgent"
        );
        let twice = task("store", 0, 0, 256) + &task("store", 1, 0, 256);
        assert_eq!(refused(twice), "two tasks are called `store`");
    }

    // TESTS: REQ-CFG-005
    #[test]
    fn a_part_is_aligned_to_its_size() {
        // The larger stack cannot start right below the smaller one, nor
        // the larger code right below the smaller.
        let description = task("small", 0, 0, 256) + &task("large", 0, 0, 4096);
        let description = description.replacen("code = 1024", "code = 64", 1);
        let system = laid_out(&description, RAM).unwrap();

        let expected = [
            (None, 0x2000_0000, 0xE000, "write"),
            (None, 0x0800_0000, 0x1_F800, "execute"),
            (Some(0), 0x2000_FF00, 0x100, "write"),
            (Some(1), 0x2000_E000, 0x1000, "write"),
            (Some(0), 0x0801_FFC0, 0x40, "execute"),
            (Some(1), 0x0801_F800, 0x400, "execute"),
        ];
        assert_eq!(layout(&system), expected);
        assert!(validate(&system.tasks, &system.regions, &system.channels));
    }

    // TESTS: REQ-CFG-005
    #[test]
    fn a_system_without_tasks_is_all_kernel() {
        let system = laid_out("", RAM).unwrap();
        let expected = [
            (None, RAM.base, RAM.size, "write"),
            (None, FLASH.base, FLASH.size, "execute"),
        ];
        assert_eq!(layout(&system), expected);
        let all = Link {
            flash: FLASH,
            ram: RAM,
        };
        assert_eq!(system.kernel, all);
        assert!(system.tasks.is_empty() && system.names.is_empty() && system.links.is_empty());
    }

    // TESTS: REQ-CFG-005
    #[test]
    fn memory_may_end_where_the_address_space_ends() {
        let top = memory(0xFFFF_0000, 0x1_0000);
        let system = System::new(&task("only", 0, 0, 256), &machine(FLASH, top)).unwrap();
        assert_eq!(layout(&system)[2], (Some(0), 0xFFFF_FF00, 0x100, "write"));
        let system = System::new(&task("only", 0, 0, 256), &machine(top, RAM)).unwrap();
        assert_eq!(layout(&system)[3], (Some(0), 0xFFFF_FC00, 0x400, "execute"));
    }

    // TESTS: REQ-CFG-005
    #[test]
    fn a_less_critical_task_that_is_more_urgent_is_refused_by_name() {
        let description = task("report", 0, 0, 256) + &task("measure", 1, 1, 256);
        assert_eq!(
            reason(&description, RAM),
            "task `report` is less critical than task `measure` but more urgent"
        );
        // As urgent, or as critical, is in order.
        let equal = task("report", 1, 0, 256) + &task("measure", 1, 1, 256);
        assert!(laid_out(&equal, RAM).is_ok());
        let equal = task("report", 0, 1, 256) + &task("measure", 1, 1, 256);
        assert!(laid_out(&equal, RAM).is_ok());
    }

    // TESTS: REQ-CFG-005
    #[test]
    fn every_part_is_a_power_of_two_and_not_too_small() {
        for stack in [0, 128, 300, 1000] {
            let reason = reason(&task("measure", 0, 0, stack), RAM);
            let expected = format!(
                "the stack of task `measure` has {stack} bytes; it must be a power of two, at least 256"
            );
            assert_eq!(reason, expected);
        }
        assert!(laid_out(&task("measure", 0, 0, MIN_STACK), RAM).is_ok());

        let with = |part: &str, size: u32| {
            let description = task("measure", 0, 0, 256).replace("code = 1024\n", "");
            let code = if part == "code" {
                String::new()
            } else {
                "code = 32\n".into()
            };
            laid_out(&format!("{description}{code}{part} = {size}\n"), RAM)
        };
        for part in ["code", "data"] {
            for size in [16, 48, 1000] {
                let expected = format!(
                    "the {part} of task `measure` has {size} bytes; it must be a power of two, at least 32"
                );
                assert_eq!(with(part, size).err(), Some(expected));
            }
            assert!(with(part, MIN_REGION).is_ok());
        }
        // No code is refused; no data is a task without variables.
        assert!(with("code", 0).is_err());
        let none = with("data", 0).unwrap();
        assert_eq!(none.links[0].ram.size, 0);
        assert_eq!(none.regions.len(), 4);
    }

    // TESTS: REQ-CFG-005
    #[test]
    fn parts_that_leave_the_kernel_nothing_are_refused() {
        let all = task("greedy", 0, 0, RAM.size);
        assert_eq!(reason(&all, RAM), "the stack of task `greedy` does not fit");
        let more = task("greedy", 0, 0, 2 * RAM.size);
        assert_eq!(
            reason(&more, RAM),
            "the stack of task `greedy` does not fit"
        );
        let second = task("first", 0, 0, RAM.size / 2) + &task("second", 0, 0, RAM.size / 2);
        assert_eq!(
            reason(&second, RAM),
            "the stack of task `second` does not fit"
        );
        let half = task("first", 0, 0, RAM.size / 2);
        assert!(laid_out(&half, RAM).is_ok());

        let code =
            |size: u32| task("greedy", 0, 0, 256).replace("code = 1024", &format!("code = {size}"));
        assert_eq!(
            reason(&code(FLASH.size), RAM),
            "the code of task `greedy` does not fit"
        );
        assert!(laid_out(&code(FLASH.size / 2), RAM).is_ok());
        let data = task("greedy", 0, 0, RAM.size / 2) + &format!("data = {}\n", RAM.size / 2);
        assert_eq!(reason(&data, RAM), "the data of task `greedy` does not fit");
    }

    // TESTS: REQ-CFG-005
    #[test]
    fn memory_that_does_not_exist_is_refused() {
        let empty = memory(0x2000_0000, 0);
        let beyond = memory(0xFFFF_0000, 0x2_0000);
        for memory in [empty, beyond] {
            assert_eq!(
                reason("", memory),
                "the RAM is empty or lies outside the address space"
            );
            assert_eq!(
                System::new("", &machine(memory, RAM)).err().as_deref(),
                Some("the flash is empty or lies outside the address space")
            );
        }
    }

    // TESTS: REQ-CFG-005
    #[test]
    fn a_name_is_a_word() {
        for name in ["", "1st", "a-b", "a b", "a::b", "f(), g"] {
            let reason = reason(&task(name, 0, 0, 256), RAM);
            assert_eq!(reason, format!("`{name}` is not the name of a task"));
        }
        assert!(laid_out(&task("_idle_2", 0, 0, 256), RAM).is_ok());
    }

    // TESTS: REQ-CFG-005
    #[test]
    fn a_description_with_anything_unknown_or_missing_is_refused() {
        let unknown_key = task("measure", 0, 0, 256) + "deadline = 5\n";
        assert!(reason(&unknown_key, RAM).contains("unknown field `deadline`"));
        assert!(reason("[kernel]\n", RAM).contains("unknown field `kernel`"));
        let missing = "[[task]]\nname = \"measure\"\npriority = 0\nstack = 256\ncode = 64\n";
        assert!(reason(missing, RAM).contains("missing field `criticality`"));
        let missing = task("measure", 0, 0, 256).replace("code = 1024\n", "");
        assert!(reason(&missing, RAM).contains("missing field `code`"));
        assert!(reason(&task("measure", 0, 0, 256).replace("= 0", "= 256"), RAM).contains("u8"));
        assert!(!reason("[[task", RAM).is_empty());
    }

    // TESTS: REQ-CFG-005
    #[test]
    fn a_task_names_the_tasks_it_notifies_and_with_what() {
        let tasks = task("store", 0, 1, 256) + &task("clock", 1, 0, 256);
        let notifies = |list: &str| format!("{tasks}notifies = {list}\n");
        // Any task may be let to notify any other: also a more urgent one
        // a less urgent one, and itself.
        let list = r#"[{ task = "store", bits = 0b101 }, { task = "clock", bits = 0x80000000 }]"#;
        let system = laid_out(&notifies(list), RAM).unwrap();
        let signals = system
            .signals
            .iter()
            .map(|signal| (signal.from, signal.to, signal.bits));
        assert_eq!(
            signals.collect::<Vec<_>>(),
            [(1, 0, 0b101), (1, 1, 0x8000_0000)]
        );
        assert!(laid_out(&tasks, RAM).unwrap().signals.is_empty());

        assert_eq!(
            reason(&notifies(r#"[{ task = "nobody", bits = 1 }]"#), RAM),
            "task `clock` notifies `nobody`, which is not a task of this system"
        );
        assert_eq!(
            reason(&notifies(r#"[{ task = "store", bits = 0 }]"#), RAM),
            "task `clock` notifies `store`, but with no notification"
        );
        let twice = r#"[{ task = "store", bits = 1 }, { task = "store", bits = 2 }]"#;
        assert_eq!(
            reason(&notifies(twice), RAM),
            "task `clock` notifies `store`, which it has named before"
        );
        // A notification is one of 32.
        assert!(
            laid_out(
                &notifies(r#"[{ task = "store", bits = 0x100000000 }]"#),
                RAM
            )
            .is_err()
        );
    }

    // TESTS: REQ-CFG-010
    #[test]
    fn a_task_says_what_its_fault_means() {
        let tasks = task("store", 0, 1, 256) + &task("clock", 1, 0, 256);
        // Of the more critical task and of the less critical one.
        let faults = |first: &str, second: &str| {
            let first = format!("code = 1024\nfault = {first}\n");
            tasks.replacen("code = 1024\n", &first, 1) + &format!("fault = {second}\n")
        };
        let policies = |description: &str| {
            let system = laid_out(description, RAM).unwrap();
            let policy = |task: &TaskConfig| match task.on_fault {
                OnFault::Stop => (0, 0, 0),
                OnFault::Halt => (1, 0, 0),
                OnFault::Report { to, bits } => (2, to, bits),
            };
            system.tasks.iter().map(policy).collect::<Vec<_>>()
        };
        // Nothing said: the task stops, and nothing else happens.
        assert_eq!(policies(&tasks), [(0, 0, 0), (0, 0, 0)]);
        assert_eq!(
            policies(&faults(r#""halt""#, r#""stop""#)),
            [(1, 0, 0), (0, 0, 0)]
        );
        let supervised = r#"{ task = "store", bits = 0b110 }"#;
        assert_eq!(
            policies(&faults(supervised, supervised)),
            [(2, 0, 0b110), (2, 0, 0b110)]
        );

        let refused = |first: &str, second: &str| reason(&faults(first, second), RAM);
        assert_eq!(
            refused(r#""stop""#, r#""halt""#),
            "a fault of task `clock` halts the system, but task `store` is more critical"
        );
        assert_eq!(
            refused(r#""restart""#, r#""stop""#),
            "a fault of task `store` means `restart`, which is neither `stop` nor `halt`"
        );
        assert_eq!(
            refused(r#"{ task = "clock", bits = 1 }"#, r#""stop""#),
            "task `store` is supervised by `clock`, which is less critical"
        );
        assert_eq!(
            refused(r#""stop""#, r#"{ task = "watch", bits = 1 }"#),
            "task `clock` is supervised by `watch`, which is not a task of this system"
        );
        assert_eq!(
            refused(r#""stop""#, r#"{ task = "store", bits = 0 }"#),
            "task `clock` is supervised by `store`, but with no notification"
        );
        // Among equally critical tasks, either may halt the system.
        let equals = task("store", 0, 1, 256) + "fault = \"halt\"\n" + &task("clock", 1, 1, 256);
        assert_eq!(
            policies(&(equals + "fault = \"halt\"\n")),
            [(1, 0, 0), (1, 0, 0)]
        );
    }

    // TESTS: REQ-CFG-008
    #[test]
    fn a_task_names_the_devices_that_are_its_own() {
        let tasks = task("store", 0, 1, 256) + &task("clock", 1, 0, 256);
        let devices = |list: &str| format!("{tasks}devices = {list}\n");
        let list = r#"[{ device = "gpio" }, { device = "uart", bits = 0b100 }]"#;
        let system = laid_out(&devices(list), RAM).unwrap();
        // The registers of each device are a region of the task, which it
        // may read and write, after the regions that every task has.
        assert_eq!(
            layout(&system)[6..],
            [
                (Some(1), 0x4001_0000, 0x20, "write"),
                (Some(1), 0x4000_4000, 0x1000, "write"),
            ]
        );
        assert!(validate(&system.tasks, &system.regions, &system.channels));
        // The interrupt of a device belongs to the task that has it.
        let interrupts = system
            .interrupts
            .iter()
            .map(|interrupt| (interrupt.line, interrupt.owner, interrupt.bits));
        assert_eq!(interrupts.collect::<Vec<_>>(), [(5, 1, 0b100)]);
        let none = laid_out(&tasks, RAM).unwrap();
        assert!(none.interrupts.is_empty());
        assert_eq!(layout(&none).len(), 6);

        let refused = |list: &str| reason(&devices(list), RAM);
        assert_eq!(
            refused(r#"[{ device = "modem" }]"#),
            "task `clock` has device `modem`, which is not a device of this machine"
        );
        assert_eq!(
            refused(r#"[{ device = "gpio" }, { device = "gpio" }]"#),
            "task `clock` has device `gpio`, which a task has already"
        );
        let both = tasks.replacen(
            "code = 1024\n",
            "code = 1024\ndevices = [{ device = \"gpio\" }]\n",
            1,
        ) + "devices = [{ device = \"gpio\" }]\n";
        assert_eq!(
            reason(&both, RAM),
            "task `clock` has device `gpio`, which a task has already"
        );
        assert_eq!(
            refused(r#"[{ device = "gpio", bits = 1 }]"#),
            "task `clock` has device `gpio`, which has no interrupt to notify of"
        );
        assert_eq!(
            refused(r#"[{ device = "uart" }]"#),
            "task `clock` has device `uart`, but no notification for its interrupt"
        );
        assert_eq!(
            refused(r#"[{ device = "uart", bits = 1 }, { device = "spare", bits = 2 }]"#),
            "task `clock` has device `spare`, whose interrupt is that of another device"
        );
        for name in ["buried", "askew"] {
            assert_eq!(
                refused(&format!("[{{ device = \"{name}\" }}]")),
                format!("task `clock` has device `{name}`, whose registers no task can be given")
            );
        }
    }

    // TESTS: REQ-CFG-008
    #[test]
    fn registers_that_no_task_can_be_given_are_told_apart() {
        let at = |base, size| Memory { base, size };
        assert!(suits(at(0x4000_0000, 0x20), FLASH, RAM));
        assert!(suits(at(0xFFFF_F000, 0x1000), FLASH, RAM));
        // Too small, no power of two, at no multiple of the size.
        assert!(!suits(at(0x4000_0000, 0x10), FLASH, RAM));
        assert!(!suits(at(0x4000_0000, 0x30), FLASH, RAM));
        assert!(!suits(at(0x4000_0800, 0x1000), FLASH, RAM));
        // In the RAM or the flash, at either end of each.
        for memory in [RAM, FLASH] {
            let last = memory.base + memory.size - 0x20;
            assert!(!suits(at(memory.base, 0x20), FLASH, RAM));
            assert!(!suits(at(last, 0x20), FLASH, RAM));
            assert!(suits(at(memory.base - 0x20, 0x20), FLASH, RAM));
            assert!(suits(at(last + 0x20, 0x20), FLASH, RAM));
        }
    }

    // TESTS: REQ-CFG-005
    // TESTS: REQ-CFG-008
    #[test]
    fn the_tables_are_printed_as_rust_source() {
        let description = task("measure", 0, 1, 1024)
            + &task("report", 1, 0, 256)
            + "sends = [\"measure\"]\nnotifies = [{ task = \"measure\", bits = 6 }]\n"
            + "devices = [{ device = \"uart\", bits = 8 }]\n"
            + "fault = { task = \"measure\", bits = 16 }\n"
            + "budget = { time = 300, period = 10000 }\n";
        let description =
            description.replacen("code = 1024\n", "code = 1024\nfault = \"halt\"\n", 1);
        let mut system = laid_out(&description, RAM).unwrap();
        // The generator makes no read-only and no shared region so far; one
        // is printed all the same.
        system.regions[2].access = Access::ReadOnly;
        system.regions[2].shared = true;

        let expected = r#"// Generated by dertos-config. Do not edit.
use dertos_kernel::config::{
    Access, Channel, Interrupt, OnFault, Owner, Region, Signal, SleepState, TaskConfig,
};

const TASKS: [TaskConfig; 2] = [
    TaskConfig { priority: 0, criticality: 1, stack: 2, on_fault: OnFault::Halt, depth: 3, budget: None },
    TaskConfig { priority: 1, criticality: 0, stack: 3, on_fault: OnFault::Report { to: 0, bits: 0x10 }, depth: 2, budget: Some(dertos_kernel::config::Budget { ticks: 450, period: 15000 }) },
];

const REGIONS: [Region; 7] = [
    Region { owner: Owner::Kernel, base: 0x20000000, size: 0xfb00, access: Access::ReadWrite, shared: false },
    Region { owner: Owner::Kernel, base: 0x08000000, size: 0x1f800, access: Access::ReadExecute, shared: false },
    Region { owner: Owner::Task(0), base: 0x2000fc00, size: 0x400, access: Access::ReadOnly, shared: true },
    Region { owner: Owner::Task(1), base: 0x2000fb00, size: 0x100, access: Access::ReadWrite, shared: false },
    Region { owner: Owner::Task(0), base: 0x0801fc00, size: 0x400, access: Access::ReadExecute, shared: false },
    Region { owner: Owner::Task(1), base: 0x0801f800, size: 0x400, access: Access::ReadExecute, shared: false },
    Region { owner: Owner::Task(1), base: 0x40004000, size: 0x1000, access: Access::ReadWrite, shared: false },
];

const CHANNELS: [Channel; 1] = [
    Channel { from: 1, to: 0 },
];

const SIGNALS: [Signal; 1] = [
    Signal { from: 1, to: 0, bits: 0x6 },
];

const INTERRUPTS: [Interrupt; 1] = [
    Interrupt { line: 5, owner: 1, bits: 0x8 },
];

const SLEEPS: [SleepState; 3] = [
    SleepState { wake: 8 },
    SleepState { wake: 150 },
    SleepState { wake: 3000 },
];

const CHECK: dertos_kernel::Check = dertos_kernel::NEVER;
"#;
        assert_eq!(system.to_string(), expected);
    }

    // TESTS: REQ-CFG-011
    #[test]
    fn a_task_allows_the_sleep_that_its_devices_and_its_latency_allow() {
        let depths = |lines: &str| {
            let description = task("driver", 0, 0, 256) + lines + &task("other", 1, 0, 256);
            let system = laid_out(&description, RAM).unwrap();
            system
                .tasks
                .iter()
                .map(|task| task.depth)
                .collect::<Vec<_>>()
        };
        // A task that says nothing allows the deepest sleep there is.
        assert_eq!(depths(""), [3, 3]);
        // Waking takes 5, 100 and 2000 microseconds.
        assert_eq!(depths("latency = 2000\n"), [3, 3]);
        assert_eq!(depths("latency = 1999\n"), [2, 3]);
        assert_eq!(depths("latency = 5\n"), [1, 3]);
        assert_eq!(depths("latency = 4\n"), [0, 3]);
        // The UART works in the two lighter states, the GPIO in one.
        let uart = "devices = [{ device = \"uart\", bits = 1 }]\n";
        let both = "devices = [{ device = \"uart\", bits = 1 }, { device = \"gpio\" }]\n";
        assert_eq!(depths(uart), [2, 3]);
        assert_eq!(depths(both), [1, 3]);
        assert_eq!(depths(&(uart.to_owned() + "latency = 99\n")), [1, 3]);
        assert_eq!(depths(&(uart.to_owned() + "latency = 3000\n")), [2, 3]);
    }

    // TESTS: REQ-BOOT-003
    #[test]
    fn the_version_of_a_system_is_the_described_one_or_the_first() {
        let described = |version: &str| {
            let text = version.to_owned() + &task("only", 0, 0, 256);
            laid_out(&text, RAM).map(|system| system.version)
        };
        assert_eq!(described(""), Ok(1));
        assert_eq!(described("version = 7\n"), Ok(7));
        assert_eq!(described("version = 4294967295\n"), Ok(u32::MAX));
        assert!(described("version = 4294967296\n").is_err());
        assert!(described("version = -1\n").is_err());
    }

    // TESTS: REQ-CFG-014
    #[test]
    fn the_time_between_two_checks_is_in_ticks_that_are_no_longer_than_described() {
        let checked = |check: &str| laid_out(&(check.to_owned() + &task("only", 0, 0, 256)), RAM);
        // Left out: the system is not checked again while it runs.
        let system = checked("").unwrap();
        assert_eq!(system.check, None);
        assert!(
            system
                .to_string()
                .ends_with("\nconst CHECK: dertos_kernel::Check = dertos_kernel::NEVER;\n")
        );
        // Three ticks in two microseconds: 5 microseconds are 7.5 ticks.
        let system = checked("check = { every = 5, bytes = 512 }\n").unwrap();
        assert_eq!(system.check, Some((7, 512)));
        assert!(system.to_string().ends_with(
            "\nconst CHECK: dertos_kernel::Check = \
             dertos_kernel::Check { every: 7, bytes: 512 };\n"
        ));
        // An hour, which no 32 bits hold in ticks.
        assert_eq!(
            checked("check = { every = 3600000000, bytes = 1 }\n")
                .unwrap()
                .check,
            Some((5_400_000_000, 1))
        );
        for (check, why) in [
            (
                "check = { every = 0, bytes = 512 }\n",
                "the time between two checks is less than a tick",
            ),
            (
                "check = { every = 5, bytes = 0 }\n",
                "a check of no bytes never comes to an end",
            ),
        ] {
            assert_eq!(checked(check).err().as_deref(), Some(why));
        }
        // Neither number goes without the other.
        assert!(checked("check = { every = 5 }\n").is_err());
        assert!(checked("check = { bytes = 512 }\n").is_err());
    }

    // TESTS: REQ-CFG-011
    #[test]
    fn the_sleep_table_is_in_ticks_that_are_no_shorter_than_waking_takes() {
        let system = laid_out(&task("only", 0, 0, 256), RAM).unwrap();
        // Three ticks in two microseconds: 5 microseconds are 7.5 ticks.
        let wakes: Vec<_> = system.sleeps.iter().map(|state| state.wake).collect();
        assert_eq!(wakes, [8, 150, 3000]);

        let unordered = Machine {
            sleeps: &[100, 5],
            ..machine(FLASH, RAM)
        };
        assert_eq!(
            System::new("", &unordered).err().as_deref(),
            Some("a sleep state of the machine wakes faster than a lighter one")
        );
    }

    // TESTS: REQ-CFG-013
    #[test]
    fn a_budget_is_in_ticks_and_one_that_cannot_be_kept_is_refused() {
        let budget = |line: &str| {
            let description = task("only", 0, 0, 256) + line;
            let system = laid_out(&description, RAM)?;
            Ok::<_, String>(system.tasks[0].budget.map(|b| (b.ticks, b.period)))
        };
        assert_eq!(budget(""), Ok(None));
        // Three ticks in two microseconds, and no fewer than the time takes.
        let both = |time, period| format!("budget = {{ time = {time}, period = {period} }}\n");
        assert_eq!(budget(&both(300, 10_000)), Ok(Some((450, 15_000))));
        assert_eq!(budget(&both(1, 1)), Ok(Some((2, 2))));
        assert_eq!(
            budget(&both(0, 100)),
            Err("task `only` has a budget of no time".to_owned())
        );
        assert_eq!(
            budget(&both(101, 100)),
            Err("task `only` has a budget longer than its period".to_owned())
        );
        // Half a budget is none.
        assert!(budget("budget = { time = 5 }\n").is_err());
    }

    // TESTS: REQ-CFG-005
    #[test]
    fn what_a_program_is_linked_into_is_printed_for_the_linker() {
        let link = Link {
            flash: memory(0x0801_F800, 0x400),
            ram: memory(0, 0),
        };
        let expected = "MEMORY\n{\n  FLASH (rx) : ORIGIN = 0x0801f800, LENGTH = 0x400\n  RAM (rw) : ORIGIN = 0x00000000, LENGTH = 0x0\n}\n";
        assert_eq!(link.to_string(), expected);
    }

    // TESTS: REQ-IMG-003
    #[test]
    fn a_trailer_is_the_length_and_the_checksum_of_an_image() {
        // The checksum of these nine bytes is 0xE3069283.
        let expected = [9, 0, 0, 0, 0x83, 0x92, 0x06, 0xE3];
        assert_eq!(trailer(b"123456789"), Ok(expected));
        // A longer image: the length takes more than one byte.
        let long = trailer(&[0; 0x1_0203]).unwrap();
        assert_eq!(long[..4], [0x03, 0x02, 0x01, 0]);
        assert_eq!(long[4..], checksum(&[0; 0x1_0203]).to_le_bytes());
        assert!(trailer(&[]).is_err());
    }
}
