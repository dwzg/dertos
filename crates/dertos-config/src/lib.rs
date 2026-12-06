//! Turns the description of a system (`system.toml`) into the tables the
//! kernel is built with.
//!
//! A board's build script gives [`System::new`] the description and the
//! memory of the machine. The description lists the tasks:
//!
//! ```toml
//! [[task]]
//! name = "measure"    # the task's entry function
//! priority = 0        # 0 is the most urgent
//! criticality = 1     # a larger number is more critical
//! stack = 1024        # bytes; a power of two
//! ```
//!
//! Every task gets a stack at the top of the RAM, and the kernel gets the
//! rest. Every task may also read and execute the flash, which holds the
//! code of all of them and of the kernel. A region is a power of two in
//! size and aligned to its size, which every supported memory protection
//! unit can express exactly. The result is printed as Rust source
//! ([`System`] implements `Display`) for the image to include.
//!
//! The generator runs on the development machine and is not proven. What it
//! produces is checked by the proven validator (`dertos_core::config`), here
//! and again when the system boots; the generator adds the reason when it
//! refuses a description (ADR 0011).

#![allow(
    clippy::arithmetic_side_effects,
    reason = "Runs while building. The sums are of addresses inside the RAM, which is checked to lie in the address space; overflow checks are on all the same"
)]

use std::fmt::{self, Display, Formatter};

use dertos_core::config::{Access, Owner, Region, TaskConfig, validate};
use serde::Deserialize;

/// The smallest stack a task may have, in bytes: room for the registers
/// that a trap saves on it, on every architecture, with as much to spare.
pub const MIN_STACK: u32 = 256;

/// A range of memory.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Memory {
    /// The first address.
    pub base: u32,
    /// The number of bytes.
    pub size: u32,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Description {
    #[serde(default, rename = "task")]
    tasks: Vec<TaskDescription>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct TaskDescription {
    name: String,
    priority: u8,
    criticality: u8,
    stack: u32,
}

/// A system laid out in memory.
pub struct System {
    /// The task table.
    pub tasks: Vec<TaskConfig>,
    /// The region table: the kernel's memory, the stack of each task, and
    /// the code of each task.
    pub regions: Vec<Region>,
    /// The name of each task's entry function.
    pub entries: Vec<String>,
    /// The kernel's memory, for the linker.
    pub kernel: Memory,
}

impl System {
    /// Reads a description and lays the system out in `ram`, with its code
    /// in `flash`.
    ///
    /// Returns the reason if the description cannot become a system.
    // IMPLEMENTS: REQ-CFG-005
    pub fn new(description: &str, flash: Memory, ram: Memory) -> Result<Self, String> {
        let description: Description = toml::from_str(description).map_err(|e| e.to_string())?;
        let described = &description.tasks;
        for task in described {
            check(task)?;
            if let Some(other) = described.iter().find(|other| !yields(task, other)) {
                return Err(format!(
                    "task `{}` is less critical than task `{}` but more urgent",
                    task.name, other.name
                ));
            }
        }

        let end = u64::from(ram.base) + u64::from(ram.size);
        if ram.size == 0 || end > 1 << 32 {
            return Err("the RAM is empty or lies outside the address space".into());
        }
        if !flash.size.is_power_of_two() || !flash.base.is_multiple_of(flash.size) {
            return Err(
                "the flash is not a power of two in size, at a multiple of its size".into(),
            );
        }

        // Stacks go downwards from the top of the RAM, each aligned to its
        // size; the kernel gets what is left below them.
        let mut kernel = ram;
        let mut regions = vec![];
        for (tid, task) in described.iter().enumerate() {
            let size = u64::from(task.stack);
            let top = u64::from(kernel.base) + u64::from(kernel.size);
            let below = top
                .checked_sub(size)
                .and_then(|base| (base / size * size).checked_sub(u64::from(kernel.base)))
                .and_then(|below| u32::try_from(below).ok());
            let Some(below) = below.filter(|below| *below > 0) else {
                return Err(format!("the stack of task `{}` does not fit", task.name));
            };
            regions.push(region(Owner::Task(tid), kernel.base + below, task.stack));
            kernel.size = below;
        }
        regions.insert(0, region(Owner::Kernel, kernel.base, kernel.size));
        // The code of all tasks is linked into one image, so each of them
        // may read and execute all of the flash, and none may write it.
        regions.extend((0..described.len()).map(|tid| Region {
            access: Access::ReadExecute,
            shared: true,
            ..region(Owner::Task(tid), flash.base, flash.size)
        }));

        let tasks: Vec<_> = (described.iter().zip(1..))
            .map(|(task, stack)| TaskConfig {
                priority: task.priority,
                criticality: task.criticality,
                stack,
            })
            .collect();
        assert!(
            validate(&tasks, &regions),
            "dertos-config made tables that the validator refuses"
        );
        Ok(Self {
            tasks,
            regions,
            entries: described.iter().map(|task| task.name.clone()).collect(),
            kernel,
        })
    }
}

/// What can be said about a task on its own.
fn check(task: &TaskDescription) -> Result<(), String> {
    let name = &task.name;
    let mut letters = name.chars();
    let starts_well = letters
        .next()
        .is_some_and(|c| c == '_' || c.is_ascii_alphabetic());
    if !starts_well || !letters.all(|c| c == '_' || c.is_ascii_alphanumeric()) {
        return Err(format!("`{name}` is not the name of a function"));
    }
    if !task.stack.is_power_of_two() || task.stack < MIN_STACK {
        return Err(format!(
            "the stack of task `{name}` has {} bytes; it must be a power of two, at least {MIN_STACK}",
            task.stack
        ));
    }
    Ok(())
}

/// Whether `a` is no more urgent than `b`, if `b` is more critical.
fn yields(a: &TaskDescription, b: &TaskDescription) -> bool {
    a.criticality >= b.criticality || a.priority >= b.priority
}

/// Private, writable memory.
fn region(owner: Owner, base: u32, size: u32) -> Region {
    Region {
        owner,
        base,
        size,
        access: Access::ReadWrite,
        shared: false,
    }
}

/// The tables as Rust source, for the image to include where the entry
/// functions of the tasks are in scope.
impl Display for System {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        writeln!(f, "// Generated by dertos-config. Do not edit.")?;
        writeln!(
            f,
            "use dertos_kernel::config::{{Access, Owner, Region, TaskConfig}};"
        )?;

        writeln!(f, "\nconst TASKS: [TaskConfig; {}] = [", self.tasks.len())?;
        for task in &self.tasks {
            let TaskConfig {
                priority,
                criticality,
                stack,
            } = task;
            writeln!(
                f,
                "    TaskConfig {{ priority: {priority}, criticality: {criticality}, stack: {stack} }},"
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

        let entries = self.entries.join(", ");
        let count = self.entries.len();
        writeln!(
            f,
            "\nconst ENTRIES: [extern \"C\" fn() -> !; {count}] = [{entries}];"
        )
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

    fn laid_out(description: &str, ram: Memory) -> Result<System, String> {
        System::new(description, FLASH, ram)
    }

    fn task(name: &str, priority: u8, criticality: u8, stack: u32) -> String {
        format!(
            "[[task]]\nname = \"{name}\"\npriority = {priority}\ncriticality = {criticality}\nstack = {stack}\n"
        )
    }

    fn reason(description: &str, ram: Memory) -> String {
        laid_out(description, ram)
            .err()
            .expect("the description is refused")
    }

    /// Where each region lies and whose it is.
    fn layout(system: &System) -> Vec<(Option<usize>, u32, u32)> {
        let owner = |region: &Region| match region.owner {
            Owner::Kernel => None,
            Owner::Task(tid) => Some(tid),
        };
        let regions = system.regions.iter();
        regions
            .map(|region| (owner(region), region.base, region.size))
            .collect()
    }

    // TESTS: REQ-CFG-005
    #[test]
    fn stacks_lie_at_the_top_of_the_ram_and_the_kernel_gets_the_rest() {
        let description = task("measure", 0, 1, 1024) + &task("report", 1, 0, 256);
        let system = laid_out(&description, RAM).unwrap();

        let expected = [
            (None, 0x2000_0000, 0xFB00),
            (Some(0), 0x2000_FC00, 0x400),
            (Some(1), 0x2000_FB00, 0x100),
            (Some(0), FLASH.base, FLASH.size),
            (Some(1), FLASH.base, FLASH.size),
        ];
        assert_eq!(layout(&system), expected);
        assert_eq!(
            system.kernel,
            Memory {
                base: 0x2000_0000,
                size: 0xFB00
            }
        );
        assert_eq!(system.entries, ["measure", "report"]);
        let tasks = system.tasks.iter();
        let tasks: Vec<_> = tasks
            .map(|t| (t.priority, t.criticality, t.stack))
            .collect();
        assert_eq!(tasks, [(0, 1, 1), (1, 0, 2)]);
        assert!(validate(&system.tasks, &system.regions));
    }

    // TESTS: REQ-CFG-005
    #[test]
    fn stacks_are_private_and_writable_and_the_code_is_shared_and_not() {
        let description = task("measure", 0, 1, 1024) + &task("report", 1, 0, 256);
        let system = laid_out(&description, RAM).unwrap();
        let kinds = system.regions.iter().map(|region| {
            let kind = match region.access {
                Access::ReadOnly => "read",
                Access::ReadWrite => "write",
                Access::ReadExecute => "execute",
            };
            (kind, region.shared)
        });
        let (stack, code) = (("write", false), ("execute", true));
        assert_eq!(kinds.collect::<Vec<_>>(), [stack, stack, stack, code, code]);
    }

    // TESTS: REQ-CFG-005
    #[test]
    fn the_flash_is_a_region_that_every_protection_unit_can_express() {
        let refused = "the flash is not a power of two in size, at a multiple of its size";
        for (base, size) in [(0x0800_0000, 0x3_0000), (0x0801_0000, 0x2_0000), (0, 0)] {
            let system = System::new("", Memory { base, size }, RAM);
            assert_eq!(system.err().as_deref(), Some(refused));
        }
        let aligned = Memory {
            base: 0,
            size: 0x2_0000,
        };
        assert!(System::new("", aligned, RAM).is_ok());
    }

    // TESTS: REQ-CFG-005
    #[test]
    fn a_stack_is_aligned_to_its_size() {
        // The larger stack cannot start right below the smaller one.
        let description = task("small", 0, 0, 256) + &task("large", 0, 0, 4096);
        let system = laid_out(&description, RAM).unwrap();

        let expected = [
            (None, 0x2000_0000, 0xE000),
            (Some(0), 0x2000_FF00, 0x100),
            (Some(1), 0x2000_E000, 0x1000),
            (Some(0), FLASH.base, FLASH.size),
            (Some(1), FLASH.base, FLASH.size),
        ];
        assert_eq!(layout(&system), expected);
        assert!(validate(&system.tasks, &system.regions));
    }

    // TESTS: REQ-CFG-005
    #[test]
    fn a_system_without_tasks_is_all_kernel() {
        let system = laid_out("", RAM).unwrap();
        assert_eq!(layout(&system), [(None, RAM.base, RAM.size)]);
        assert_eq!(system.kernel, RAM);
        assert!(system.tasks.is_empty() && system.entries.is_empty());
    }

    // TESTS: REQ-CFG-005
    #[test]
    fn the_ram_may_end_where_the_address_space_ends() {
        let ram = Memory {
            base: 0xFFFF_0000,
            size: 0x1_0000,
        };
        let system = laid_out(&task("only", 0, 0, 256), ram).unwrap();
        let expected = [
            (None, 0xFFFF_0000, 0xFF00),
            (Some(0), 0xFFFF_FF00, 0x100),
            (Some(0), FLASH.base, FLASH.size),
        ];
        assert_eq!(layout(&system), expected);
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
    fn a_stack_is_a_power_of_two_and_not_too_small() {
        for stack in [0, 128, 300, 1000] {
            let reason = reason(&task("measure", 0, 0, stack), RAM);
            assert!(
                reason.starts_with("the stack of task `measure` has"),
                "{reason}"
            );
        }
        assert!(laid_out(&task("measure", 0, 0, MIN_STACK), RAM).is_ok());
    }

    // TESTS: REQ-CFG-005
    #[test]
    fn stacks_that_leave_the_kernel_nothing_are_refused() {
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
    }

    // TESTS: REQ-CFG-005
    #[test]
    fn memory_that_does_not_exist_is_refused() {
        let empty = Memory {
            base: 0x2000_0000,
            size: 0,
        };
        assert_eq!(
            reason("", empty),
            "the RAM is empty or lies outside the address space"
        );
        let beyond = Memory {
            base: 0xFFFF_0000,
            size: 0x2_0000,
        };
        assert_eq!(
            reason("", beyond),
            "the RAM is empty or lies outside the address space"
        );
    }

    // TESTS: REQ-CFG-005
    #[test]
    fn a_name_is_the_name_of_a_function() {
        for name in ["", "1st", "a-b", "a b", "a::b", "f(), g"] {
            let reason = reason(&task(name, 0, 0, 256), RAM);
            assert_eq!(reason, format!("`{name}` is not the name of a function"));
        }
        assert!(laid_out(&task("_idle_2", 0, 0, 256), RAM).is_ok());
    }

    // TESTS: REQ-CFG-005
    #[test]
    fn a_description_with_anything_unknown_or_missing_is_refused() {
        let unknown_key = task("measure", 0, 0, 256) + "budget = 5\n";
        assert!(reason(&unknown_key, RAM).contains("unknown field `budget`"));
        assert!(reason("[kernel]\n", RAM).contains("unknown field `kernel`"));
        let missing = "[[task]]\nname = \"measure\"\npriority = 0\nstack = 256\n";
        assert!(reason(missing, RAM).contains("missing field `criticality`"));
        assert!(reason(&task("measure", 0, 0, 256).replace("= 0", "= 256"), RAM).contains("u8"));
        assert!(!reason("[[task", RAM).is_empty());
    }

    // TESTS: REQ-CFG-005
    #[test]
    fn the_tables_are_printed_as_rust_source() {
        let description = task("measure", 0, 1, 1024) + &task("report", 1, 0, 256);
        let mut system = laid_out(&description, RAM).unwrap();
        // The generator makes no read-only region so far; one is printed
        // all the same.
        system.regions[1].access = Access::ReadOnly;

        let expected = r#"// Generated by dertos-config. Do not edit.
use dertos_kernel::config::{Access, Owner, Region, TaskConfig};

const TASKS: [TaskConfig; 2] = [
    TaskConfig { priority: 0, criticality: 1, stack: 1 },
    TaskConfig { priority: 1, criticality: 0, stack: 2 },
];

const REGIONS: [Region; 5] = [
    Region { owner: Owner::Kernel, base: 0x20000000, size: 0xfb00, access: Access::ReadWrite, shared: false },
    Region { owner: Owner::Task(0), base: 0x2000fc00, size: 0x400, access: Access::ReadOnly, shared: false },
    Region { owner: Owner::Task(1), base: 0x2000fb00, size: 0x100, access: Access::ReadWrite, shared: false },
    Region { owner: Owner::Task(0), base: 0x08000000, size: 0x20000, access: Access::ReadExecute, shared: true },
    Region { owner: Owner::Task(1), base: 0x08000000, size: 0x20000, access: Access::ReadExecute, shared: true },
];

const ENTRIES: [extern "C" fn() -> !; 2] = [measure, report];
"#;
        assert_eq!(system.to_string(), expected);
    }
}
