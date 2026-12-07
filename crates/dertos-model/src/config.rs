//! The model of the configuration validator, and the comparison of the core
//! with it.

use core::ops::Range;

use dertos_core::config::{self, Access, Budget, Channel, OnFault, Owner, Region, TaskConfig};

/// The task that owns a region, unless the kernel does.
fn task_of(region: &Region) -> Option<usize> {
    match region.owner {
        Owner::Kernel => None,
        Owner::Task(tid) => Some(tid),
    }
}

/// The addresses of a region.
fn addresses(region: &Region) -> Range<u64> {
    let base = u64::from(region.base);
    base..base + u64::from(region.size)
}

fn writable(region: &Region) -> bool {
    matches!(region.access, Access::ReadWrite)
}

fn executable(region: &Region) -> bool {
    matches!(region.access, Access::ReadExecute)
}

/// Whether every region exists, has an owner that exists, and meets a
/// region of another owner only where both are shared between tasks and no
/// less critical task can write; and whether no writable region meets an
/// executable one.
pub fn regions_valid(tasks: &[TaskConfig], regions: &[Region]) -> bool {
    let criticality = |tid: usize| tasks.get(tid).map_or(0, |task| task.criticality);
    let well_formed = |region: &Region| {
        let owner_exists = match task_of(region) {
            None => !region.shared,
            Some(tid) => tid < tasks.len(),
        };
        !addresses(region).is_empty() && addresses(region).end <= 1 << 32 && owner_exists
    };
    let meet = |a: &Region, b: &Region| {
        let (a, b) = (addresses(a), addresses(b));
        a.start.max(b.start) < a.end.min(b.end)
    };
    let apart = |a: &Region, b: &Region| match (task_of(a), task_of(b)) {
        (None, None) => true,
        (Some(ta), Some(tb)) if ta == tb => true,
        (Some(ta), Some(tb)) if a.shared && b.shared => {
            !meet(a, b) || !writable(a) || criticality(ta) >= criticality(tb)
        }
        _ => !meet(a, b),
    };
    let injects = |a: &Region, b: &Region| writable(a) && executable(b) && meet(a, b);
    regions.iter().all(well_formed)
        && regions
            .iter()
            .all(|a| regions.iter().all(|b| apart(a, b) && !injects(a, b)))
}

/// Whether every task has a private, writable stack of its own, no task is
/// more urgent than a more critical one, and the fault of a task neither
/// stops the system while a more critical task exists, nor is left to a
/// supervisor that does not exist or is less critical.
pub fn tasks_valid(tasks: &[TaskConfig], regions: &[Region]) -> bool {
    let own_stack = |(tid, task): (usize, &TaskConfig)| {
        regions
            .get(task.stack)
            .is_some_and(|stack| task_of(stack) == Some(tid) && writable(stack) && !stack.shared)
    };
    let in_order =
        |a: &TaskConfig, b: &TaskConfig| a.criticality >= b.criticality || a.priority >= b.priority;
    let at_least = |level: u8| move |other: &TaskConfig| other.criticality >= level;
    let contained = |task: &TaskConfig| match task.on_fault {
        OnFault::Stop => true,
        OnFault::Halt => !tasks
            .iter()
            .any(|other| other.criticality > task.criticality),
        OnFault::Report { to, .. } => tasks.get(to).is_some_and(at_least(task.criticality)),
    };
    // A budget is some time, and fits into its period.
    let kept = |task: &TaskConfig| {
        task.budget
            .is_none_or(|budget| (1..=budget.period).contains(&budget.ticks))
    };
    tasks.iter().enumerate().all(own_stack)
        && tasks.iter().all(|a| tasks.iter().all(|b| in_order(a, b)))
        && tasks.iter().all(contained)
        && tasks.iter().all(kept)
}

/// Whether every channel leads from a task to a more urgent one.
pub fn channels_valid(tasks: &[TaskConfig], channels: &[Channel]) -> bool {
    let priority = |tid: usize| tasks.get(tid).map(|task| task.priority);
    channels.iter().all(|channel| {
        matches!((priority(channel.from), priority(channel.to)), (Some(from), Some(to)) if to < from)
    })
}

/// Whether the configuration keeps every task from disturbing the kernel
/// and every more critical task.
pub fn validate(tasks: &[TaskConfig], regions: &[Region], channels: &[Channel]) -> bool {
    regions_valid(tasks, regions) && tasks_valid(tasks, regions) && channels_valid(tasks, channels)
}

/// Whether the addresses from `low` up to `high` lie in the stack of task
/// `tid`.
pub fn stack_holds(
    tasks: &[TaskConfig],
    regions: &[Region],
    tid: usize,
    low: u64,
    high: u64,
) -> bool {
    let stack = tasks.get(tid).and_then(|task| regions.get(task.stack));
    stack
        .map(addresses)
        .is_some_and(|stack| stack.start <= low && low <= high && high <= stack.end)
}

/// Whether the core and the model agree on where the stack of `tid` is.
fn agree_on_stack(
    tasks: &[TaskConfig],
    regions: &[Region],
    tid: usize,
    (low, high): (u64, u64),
) -> bool {
    config::stack_holds(tasks, regions, tid, low, high)
        == stack_holds(tasks, regions, tid, low, high)
}

/// Compares the core's validator with the model on one configuration.
/// Returns the name of the first function whose result differs.
pub fn compare(
    tasks: &[TaskConfig],
    regions: &[Region],
    channels: &[Channel],
) -> Result<(), &'static str> {
    if config::regions_valid(tasks, regions) != regions_valid(tasks, regions) {
        return Err("regions_valid");
    }
    if config::tasks_valid(tasks, regions) != tasks_valid(tasks, regions) {
        return Err("tasks_valid");
    }
    if config::channels_valid(tasks, channels) != channels_valid(tasks, channels) {
        return Err("channels_valid");
    }
    if config::validate(tasks, regions, channels) != validate(tasks, regions, channels) {
        return Err("validate");
    }
    Ok(())
}

/// A valid configuration: a critical task and a less critical one, each
/// with a stack, the kernel's memory, and a buffer that the first writes and
/// the second reads. The second may send messages to the first. A fault of
/// the first stops the system, and the first is the supervisor of the
/// second.
const TASKS: [TaskConfig; 2] = [task(0, 1, 1, OnFault::Halt), task(1, 0, 2, report(0))];
const REGIONS: [Region; 5] = [
    region(Owner::Kernel, 0x2000_0000, 0x1000, false),
    region(Owner::Task(0), 0x2000_1000, 0x400, false),
    region(Owner::Task(1), 0x2000_1400, 0x400, false),
    region(Owner::Task(0), 0x2000_2000, 0x100, true),
    Region {
        access: Access::ReadOnly,
        ..region(Owner::Task(1), 0x2000_2000, 0x100, true)
    },
];

const CHANNELS: [Channel; 1] = [Channel { from: 1, to: 0 }];

const fn task(priority: u8, criticality: u8, stack: usize, on_fault: OnFault) -> TaskConfig {
    TaskConfig {
        priority,
        criticality,
        stack,
        on_fault,
        depth: 0,
        budget: None,
    }
}

const fn budget(ticks: u64, period: u64) -> Option<Budget> {
    Some(Budget { ticks, period })
}

const fn report(to: usize) -> OnFault {
    OnFault::Report { to, bits: 1 }
}

const fn region(owner: Owner, base: u32, size: u32, shared: bool) -> Region {
    Region {
        owner,
        base,
        size,
        access: Access::ReadWrite,
        shared,
    }
}

/// The values that a change gives to a field.
const SMALL: [u8; 3] = [0, 1, u8::MAX];
const STACKS: [usize; 3] = [0, 2, REGIONS.len()];
const POLICIES: [OnFault; 5] = [
    OnFault::Stop,
    OnFault::Halt,
    report(0),
    report(1),
    report(TASKS.len()),
];
const BUDGETS: [Option<Budget>; 4] = [None, budget(1, 1), budget(0, 1), budget(2, 1)];
const OWNERS: [Owner; 4] = [
    Owner::Kernel,
    Owner::Task(0),
    Owner::Task(1),
    Owner::Task(TASKS.len()),
];
const BASES: [u32; 3] = [0x2000_0000, 0x2000_1200, 0xFFFF_FF00];
const SIZES: [u32; 3] = [0, 0x100, 0x1000];
const ACCESSES: [Access; 3] = [Access::ReadOnly, Access::ReadWrite, Access::ReadExecute];
const SHARED: [bool; 2] = [false, true];
const ENDS: [usize; 3] = [0, 1, TASKS.len()];

/// Tasks and ranges of addresses to look for in a stack: around the stack of
/// the first task, in the other one's, empty, and ending before it starts.
const TIDS: [usize; 3] = [0, 1, TASKS.len()];
const RANGES: [(u64, u64); 6] = [
    (0x2000_1000, 0x2000_1400),
    (0x2000_0FFF, 0x2000_1020),
    (0x2000_13E0, 0x2000_1401),
    (0x2000_1400, 0x2000_1400),
    (0x2000_1700, 0x2000_1720),
    (0x2000_1020, 0x2000_1000),
];

/// The number of ways to change one field of a task, of a region, of a
/// channel, and of the configuration; the last one of these is to change
/// nothing.
const TASK_CHANGES: usize =
    SMALL.len() + SMALL.len() + STACKS.len() + POLICIES.len() + BUDGETS.len();
const REGION_CHANGES: usize =
    OWNERS.len() + BASES.len() + SIZES.len() + ACCESSES.len() + SHARED.len();
const CHANNEL_CHANGES: usize = ENDS.len() + ENDS.len();
const CHANGES: usize = TASKS.len() * TASK_CHANGES
    + REGIONS.len() * REGION_CHANGES
    + CHANNELS.len() * CHANNEL_CHANGES
    + 1;

/// Makes change number `change` to the configuration.
fn apply(
    change: usize,
    tasks: &mut [TaskConfig],
    regions: &mut [Region],
    channels: &mut [Channel],
) {
    let (tid, field) = (change / TASK_CHANGES, change % TASK_CHANGES);
    if let Some(task) = tasks.get_mut(tid) {
        match (field / SMALL.len(), field % SMALL.len()) {
            (0, value) => task.priority = SMALL[value],
            (1, value) => task.criticality = SMALL[value],
            (2, value) => task.stack = STACKS[value],
            _ => match POLICIES.get(field - 3 * SMALL.len()) {
                Some(policy) => task.on_fault = *policy,
                None => task.budget = BUDGETS[field - 3 * SMALL.len() - POLICIES.len()],
            },
        }
        return;
    }
    let change = change - TASKS.len() * TASK_CHANGES;
    let (index, mut field) = (change / REGION_CHANGES, change % REGION_CHANGES);
    let Some(region) = regions.get_mut(index) else {
        let change = change - REGIONS.len() * REGION_CHANGES;
        if let Some(channel) = channels.get_mut(change / CHANNEL_CHANGES) {
            match (change % CHANNEL_CHANGES / ENDS.len(), change % ENDS.len()) {
                (0, value) => channel.from = ENDS[value],
                (_, value) => channel.to = ENDS[value],
            }
        }
        return;
    };
    // The first table that `field` fits into says which field to change.
    if let Some(owner) = OWNERS.get(field) {
        region.owner = *owner;
        return;
    }
    field -= OWNERS.len();
    if let Some(base) = BASES.get(field) {
        region.base = *base;
        return;
    }
    field -= BASES.len();
    if let Some(size) = SIZES.get(field) {
        region.size = *size;
        return;
    }
    field -= SIZES.len();
    if let Some(access) = ACCESSES.get(field) {
        region.access = *access;
        return;
    }
    region.shared = SHARED[field - ACCESSES.len()];
}

/// Compares the core's validator with the model on a valid configuration
/// and on every configuration that differs from it in one or two fields.
///
/// Returns the number of configurations and how many of them are valid, or
/// the name of the first function whose result differs from the model's.
pub fn check() -> Result<(u32, u32), &'static str> {
    let (mut cases, mut valid) = (0u32, 0u32);
    for first in 0..CHANGES {
        for second in 0..CHANGES {
            let (mut tasks, mut regions, mut channels) = (TASKS, REGIONS, CHANNELS);
            apply(first, &mut tasks, &mut regions, &mut channels);
            apply(second, &mut tasks, &mut regions, &mut channels);
            compare(&tasks, &regions, &channels)?;
            for tid in TIDS {
                if !RANGES
                    .iter()
                    .all(|range| agree_on_stack(&tasks, &regions, tid, *range))
                {
                    return Err("stack_holds");
                }
            }
            cases += 1;
            valid += u32::from(validate(&tasks, &regions, &channels));
        }
    }
    Ok((cases, valid))
}

#[cfg(test)]
mod tests {
    use super::*;

    // TESTS: REQ-CFG-001
    // TESTS: REQ-CFG-002
    // TESTS: REQ-CFG-003
    // TESTS: REQ-CFG-007
    // TESTS: REQ-CFG-009
    // TESTS: REQ-CFG-012
    #[test]
    fn core_agrees_with_model_on_every_small_change_of_a_valid_configuration() {
        let (cases, valid) = check().unwrap();
        assert_eq!(cases as usize, CHANGES * CHANGES);
        // Both verdicts occur often enough to mean something.
        assert!(valid > 100 && cases - valid > 100, "{valid} of {cases}");
    }

    #[test]
    fn the_configuration_that_is_changed_is_valid() {
        assert!(validate(&TASKS, &REGIONS, &CHANNELS));
        assert!(config::validate(&TASKS, &REGIONS, &CHANNELS));
    }

    // TESTS: REQ-CTX-002
    #[test]
    fn the_ranges_looked_for_lie_in_a_stack_and_outside() {
        let found = |tid| RANGES.map(|(low, high)| stack_holds(&TASKS, &REGIONS, tid, low, high));
        assert_eq!(found(0), [true, false, false, true, false, false]);
        assert_eq!(found(1), [false, false, false, true, true, false]);
        assert_eq!(found(2), [false; 6]);
    }
}

/// Model-checked proofs (run with `cargo kani`).
#[cfg(kani)]
mod proofs {
    use super::*;

    const MAX_TASKS: usize = 2;
    const MAX_REGIONS: usize = 2;
    const MAX_CHANNELS: usize = 2;

    // MODEL-CHECKS: REQ-CFG-001
    // MODEL-CHECKS: REQ-CFG-002
    // MODEL-CHECKS: REQ-CFG-003
    // MODEL-CHECKS: REQ-CFG-006
    // MODEL-CHECKS: REQ-CFG-007
    // MODEL-CHECKS: REQ-CFG-009
    // MODEL-CHECKS: REQ-CFG-012
    #[kani::proof]
    #[kani::unwind(5)]
    fn validate_agrees_with_model() {
        let tasks: [TaskConfig; MAX_TASKS] = core::array::from_fn(|_| TaskConfig {
            priority: kani::any(),
            criticality: kani::any(),
            stack: kani::any(),
            on_fault: crate::proofs::any_policy(),
            depth: kani::any(),
            budget: crate::proofs::any_budget(),
        });
        let regions: [Region; MAX_REGIONS] = core::array::from_fn(|_| Region {
            owner: if kani::any() {
                Owner::Kernel
            } else {
                Owner::Task(kani::any())
            },
            base: kani::any(),
            size: kani::any(),
            access: match kani::any::<u8>() % 3 {
                0 => Access::ReadOnly,
                1 => Access::ReadWrite,
                _ => Access::ReadExecute,
            },
            shared: kani::any(),
        });
        let channels: [Channel; MAX_CHANNELS] = core::array::from_fn(|_| Channel {
            from: kani::any(),
            to: kani::any(),
        });
        let channels = &channels[..kani::any_where(|count| *count <= MAX_CHANNELS)];
        for task_count in 0..=MAX_TASKS {
            for region_count in 0..=MAX_REGIONS {
                assert!(compare(&tasks[..task_count], &regions[..region_count], channels).is_ok());
            }
        }
    }

    // MODEL-CHECKS: REQ-CTX-002
    #[kani::proof]
    #[kani::unwind(5)]
    fn stack_holds_agrees_with_model() {
        let tasks: [TaskConfig; MAX_TASKS] = core::array::from_fn(|_| TaskConfig {
            priority: 0,
            criticality: 0,
            stack: kani::any(),
            on_fault: OnFault::Stop,
            depth: 0,
            budget: None,
        });
        let regions: [Region; MAX_REGIONS] = core::array::from_fn(|_| Region {
            owner: Owner::Kernel,
            base: kani::any(),
            size: kani::any(),
            access: Access::ReadWrite,
            shared: false,
        });
        let (tid, range) = (kani::any(), kani::any());
        for task_count in 0..=MAX_TASKS {
            for region_count in 0..=MAX_REGIONS {
                let (tasks, regions) = (&tasks[..task_count], &regions[..region_count]);
                assert!(agree_on_stack(tasks, regions, tid, range));
            }
        }
    }
}
