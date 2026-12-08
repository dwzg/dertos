//! The static configuration of a system, and the check that it keeps tasks
//! apart.
//!
//! Tables describe a system and never change while it runs. Three of them
//! decide whether tasks can disturb each other: its tasks, its memory
//! regions, and its channels, which say who may send messages to whom. [`validate`] accepts a configuration only if no task
//! can disturb the kernel or a more critical task through memory, through
//! its priority, by making it wait or by its fault (ADR 0009). It runs when
//! a system is built and again when it boots.
//!
//! Proven in `proofs/DeRTOS/Proofs/Config.lean`.

/// What unprivileged code may do with a memory region.
///
/// There is deliberately no writable and executable variant: memory that a
/// task can both write and execute lets an attacker run injected code.
// IMPLEMENTS: REQ-MPU-002
#[derive(Clone, Copy)]
pub enum Access {
    /// Read only (constant data).
    ReadOnly,
    /// Read and write (data, stack).
    ReadWrite,
    /// Read and execute (code).
    ReadExecute,
}

/// Who a memory region belongs to.
#[derive(Clone, Copy)]
pub enum Owner {
    /// The kernel. No task has any access.
    Kernel,
    /// The task with this index in the task table.
    Task(usize),
}

/// One entry of the static region table: a range of addresses, whose it is,
/// and what its owner may do there.
#[derive(Clone, Copy)]
pub struct Region {
    /// Whose memory this is.
    pub owner: Owner,
    /// The first address.
    pub base: u32,
    /// The number of bytes.
    pub size: u32,
    /// What the owning task may do here. Means nothing for the kernel.
    pub access: Access,
    /// Whether the region may overlap a region of another task.
    pub shared: bool,
}

/// What the fault of a task means for the rest of the system.
#[derive(Clone, Copy)]
pub enum OnFault {
    /// Nothing: the task is stopped, and stays so.
    Stop,
    /// The system goes to its safe state.
    Halt,
    /// Task `to`, the supervisor of the task, is notified with `bits`, and
    /// may restart the task.
    Report {
        /// The supervisor.
        to: usize,
        /// The notifications that it gets: one bit each.
        bits: u32,
    },
}

/// How much processor time a task may use: `ticks` in every period of
/// `period` ticks.
#[derive(Clone, Copy)]
pub struct Budget {
    /// The time that the task may run in one period.
    pub ticks: u64,
    /// The length of a period.
    pub period: u64,
}

/// One entry of the static task table.
#[derive(Clone, Copy)]
pub struct TaskConfig {
    /// Scheduling priority. 0 is the most urgent.
    pub priority: u8,
    /// How critical the task is. A larger number is more critical.
    pub criticality: u8,
    /// The index of the region that holds the task's stack.
    pub stack: usize,
    /// What a fault of the task means.
    pub on_fault: OnFault,
    /// How deep the machine may sleep while the task waits for a message:
    /// 0 for not at all, and otherwise at most as deep as the sleep state
    /// of this number.
    pub depth: usize,
    /// How much processor time the task may use, or `None` for as much as
    /// it gets.
    pub budget: Option<Budget>,
}

/// One entry of the static channel table: a task that may send messages,
/// and the task that it may send them to. The sender waits for the answer.
#[derive(Clone, Copy)]
pub struct Channel {
    /// The index of the task that sends.
    pub from: usize,
    /// The index of the task that receives and answers.
    pub to: usize,
}

/// One entry of the static signal table: a task that may notify another,
/// and the notifications that it may set for it. Notifying never makes the
/// sender wait, so any task may be allowed to notify any other.
#[derive(Clone, Copy)]
pub struct Signal {
    /// The index of the task that notifies.
    pub from: usize,
    /// The index of the task that is notified.
    pub to: usize,
    /// The notifications that `from` may set for `to`: one bit each.
    pub bits: u32,
}

/// An interrupt line that belongs to a task: when a device raises it, the
/// task gets the notifications `bits`.
#[derive(Clone, Copy)]
pub struct Interrupt {
    /// The interrupt line, as the board numbers it.
    pub line: u32,
    /// The task that it belongs to.
    pub owner: usize,
    /// The notifications that it sets: one bit each, and at least one.
    pub bits: u32,
}

/// One entry of the static sleep table: a sleep state of the machine. The
/// table lists them from the lightest, and the state with number `k` is
/// entry `k - 1`: number 0 is no sleep state, but the processor waiting
/// with everything else on.
#[derive(Clone, Copy)]
pub struct SleepState {
    /// How long the processor takes to wake from it, in clock ticks.
    pub wake: u64,
}

/// One past the last address there is.
const ADDRESS_SPACE: u64 = 0x1_0000_0000;

/// The first address past `region`.
fn limit(region: Region) -> u64 {
    region.base as u64 + region.size as u64
}

/// Whether `a` and `b` have an address in common.
fn overlap(a: Region, b: Region) -> bool {
    (a.base as u64) < limit(b) && (b.base as u64) < limit(a)
}

fn same_owner(a: Owner, b: Owner) -> bool {
    match a {
        Owner::Kernel => match b {
            Owner::Kernel => true,
            Owner::Task(_) => false,
        },
        Owner::Task(ta) => match b {
            Owner::Kernel => false,
            Owner::Task(tb) => ta == tb,
        },
    }
}

/// The criticality of task `tid`, or the lowest if there is no such task. A
/// configuration that names a task that does not exist is rejected anyway.
fn criticality(tasks: &[TaskConfig], tid: usize) -> u8 {
    if tid < tasks.len() {
        tasks[tid].criticality
    } else {
        0
    }
}

/// Whether `a` may overlap `b`, which has another owner: both are shared
/// between tasks, and `a` is writable only if its owner is at least as
/// critical as the owner of `b`.
fn may_overlap(tasks: &[TaskConfig], a: Region, b: Region) -> bool {
    match a.owner {
        Owner::Kernel => false,
        Owner::Task(ta) => match b.owner {
            Owner::Kernel => false,
            Owner::Task(tb) => {
                let harmless = match a.access {
                    Access::ReadWrite => criticality(tasks, ta) >= criticality(tasks, tb),
                    Access::ReadOnly => true,
                    Access::ReadExecute => true,
                };
                a.shared && b.shared && harmless
            }
        },
    }
}

/// Whether memory that can be written through `a` can be executed through
/// `b`, whoever owns the two.
// IMPLEMENTS: REQ-CFG-006
fn injects(a: Region, b: Region) -> bool {
    match a.access {
        Access::ReadOnly => false,
        Access::ReadWrite => match b.access {
            Access::ReadOnly => false,
            Access::ReadWrite => false,
            Access::ReadExecute => overlap(a, b),
        },
        Access::ReadExecute => false,
    }
}

/// Whether `a` leaves `b` undisturbed.
fn apart(tasks: &[TaskConfig], a: Region, b: Region) -> bool {
    !injects(a, b) && (same_owner(a.owner, b.owner) || !overlap(a, b) || may_overlap(tasks, a, b))
}

/// Whether `a` leaves every region undisturbed.
fn apart_from_all(tasks: &[TaskConfig], regions: &[Region], a: Region) -> bool {
    let mut ok = true;
    let mut i: usize = 0;
    while i < regions.len() {
        if !apart(tasks, a, regions[i]) {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// Whether the owner of a region exists. Kernel memory is never shared.
fn owned(tasks: &[TaskConfig], owner: Owner, shared: bool) -> bool {
    match owner {
        Owner::Kernel => !shared,
        Owner::Task(tid) => tid < tasks.len(),
    }
}

/// Whether `region` is a range of addresses that exists, with an owner that
/// exists.
fn well_formed(tasks: &[TaskConfig], region: Region) -> bool {
    region.size > 0 && limit(region) <= ADDRESS_SPACE && owned(tasks, region.owner, region.shared)
}

/// Whether every region is well-formed and leaves every other undisturbed.
// IMPLEMENTS: REQ-CFG-001
// IMPLEMENTS: REQ-KRN-001
pub fn regions_valid(tasks: &[TaskConfig], regions: &[Region]) -> bool {
    let mut ok = true;
    let mut i: usize = 0;
    while i < regions.len() {
        let region = regions[i];
        if !(well_formed(tasks, region) && apart_from_all(tasks, regions, region)) {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// Whether the stack of task `tid` is a region of its own that it can write
/// and shares with nobody.
fn stack_valid(regions: &[Region], tid: usize, entry: TaskConfig) -> bool {
    if entry.stack < regions.len() {
        let stack = regions[entry.stack];
        let writable = match stack.access {
            Access::ReadWrite => true,
            Access::ReadOnly => false,
            Access::ReadExecute => false,
        };
        same_owner(stack.owner, Owner::Task(tid)) && writable && !stack.shared
    } else {
        false
    }
}

/// Whether no task that is more critical than `a` is less urgent than `a`.
fn yields_to_all(tasks: &[TaskConfig], a: TaskConfig) -> bool {
    let mut ok = true;
    let mut i: usize = 0;
    while i < tasks.len() {
        let b = tasks[i];
        if a.criticality < b.criticality && a.priority < b.priority {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// Whether no task is more critical than `level`.
fn most_critical(tasks: &[TaskConfig], level: u8) -> bool {
    let mut ok = true;
    let mut i: usize = 0;
    while i < tasks.len() {
        let other = tasks[i];
        if level < other.criticality {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// Whether a fault of the task `entry` stops or restarts no task that is
/// more critical than it: if its fault means the safe state of the system,
/// no task is more critical, and if it has a supervisor, that task exists
/// and is at least as critical.
fn fault_valid(tasks: &[TaskConfig], entry: TaskConfig) -> bool {
    let policy = entry.on_fault;
    match policy {
        OnFault::Stop => true,
        OnFault::Halt => most_critical(tasks, entry.criticality),
        OnFault::Report { to, .. } => {
            if to < tasks.len() {
                let supervisor = tasks[to];
                entry.criticality <= supervisor.criticality
            } else {
                false
            }
        }
    }
}

/// Whether the budget of `entry`, if it has one, is more than nothing and
/// no more than its period. So a period is never nothing either, and the
/// time by which the task has used its budget up or its period ends is
/// after the time at which the task begins to run.
fn budget_valid(entry: TaskConfig) -> bool {
    match entry.budget {
        Some(budget) => 0 < budget.ticks && budget.ticks <= budget.period,
        None => true,
    }
}

/// Whether every task has a valid stack, yields to every more critical
/// task, stops or restarts none by its fault, and has a budget that it can
/// keep.
// IMPLEMENTS: REQ-CFG-002
// IMPLEMENTS: REQ-CFG-003
// IMPLEMENTS: REQ-CFG-009
// IMPLEMENTS: REQ-CFG-012
// IMPLEMENTS: REQ-KRN-001
pub fn tasks_valid(tasks: &[TaskConfig], regions: &[Region]) -> bool {
    let mut ok = true;
    let mut i: usize = 0;
    while i < tasks.len() {
        let entry = tasks[i];
        if !(stack_valid(regions, i, entry)
            && yields_to_all(tasks, entry)
            && fault_valid(tasks, entry)
            && budget_valid(entry))
        {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// Whether both tasks of `channel` exist and the receiver is more urgent
/// than the sender. The receiver is then at least as critical as well,
/// because no task is more urgent than a more critical one.
fn channel_valid(tasks: &[TaskConfig], channel: Channel) -> bool {
    if channel.from < tasks.len() {
        if channel.to < tasks.len() {
            let from = tasks[channel.from];
            let to = tasks[channel.to];
            to.priority < from.priority
        } else {
            false
        }
    } else {
        false
    }
}

/// Whether every task sends only to tasks that are more urgent than it. A
/// sender waits for its receiver, so no task then waits for a less urgent
/// one, and tasks cannot wait for each other in a circle.
// IMPLEMENTS: REQ-CFG-007
// IMPLEMENTS: REQ-KRN-001
pub fn channels_valid(tasks: &[TaskConfig], channels: &[Channel]) -> bool {
    let mut ok = true;
    let mut i: usize = 0;
    while i < channels.len() {
        if !channel_valid(tasks, channels[i]) {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// Whether the configuration keeps every task from disturbing the kernel
/// and every more critical task.
// IMPLEMENTS: REQ-CFG-001
// IMPLEMENTS: REQ-CFG-002
// IMPLEMENTS: REQ-CFG-003
// IMPLEMENTS: REQ-CFG-006
// IMPLEMENTS: REQ-CFG-007
// IMPLEMENTS: REQ-CFG-009
// IMPLEMENTS: REQ-CFG-012
// IMPLEMENTS: REQ-KRN-001
pub fn validate(tasks: &[TaskConfig], regions: &[Region], channels: &[Channel]) -> bool {
    regions_valid(tasks, regions) && tasks_valid(tasks, regions) && channels_valid(tasks, channels)
}

/// Whether the addresses from `low` up to, but not including, `high` lie in
/// the stack of task `tid`. With `low` equal to `high` the question is
/// whether that is a position in the stack; its two ends are.
///
/// The kernel asks this before it reads what the processor saved on a
/// task's stack, and stops a task whose stack pointer has left its stack.
// IMPLEMENTS: REQ-CTX-002
// IMPLEMENTS: REQ-KRN-001
pub fn stack_holds(
    tasks: &[TaskConfig],
    regions: &[Region],
    tid: usize,
    low: u64,
    high: u64,
) -> bool {
    if tid < tasks.len() {
        let stack = tasks[tid].stack;
        if stack < regions.len() {
            let region = regions[stack];
            region.base as u64 <= low && low <= high && high <= limit(region)
        } else {
            false
        }
    } else {
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const fn task(priority: u8, criticality: u8, stack: usize) -> TaskConfig {
        TaskConfig {
            priority,
            criticality,
            stack,
            on_fault: OnFault::Stop,
            depth: 0,
            budget: None,
        }
    }

    const fn region(owner: Owner, base: u32, size: u32, access: Access) -> Region {
        Region {
            owner,
            base,
            size,
            access,
            shared: false,
        }
    }

    const fn shared(region: Region) -> Region {
        Region {
            shared: true,
            ..region
        }
    }

    /// A critical task 0 and a less critical task 1, each with a stack, and
    /// the kernel's memory.
    const TASKS: [TaskConfig; 2] = [task(0, 2, 1), task(1, 1, 2)];
    const KERNEL: Region = region(Owner::Kernel, 0x2000_0000, 0x1000, Access::ReadWrite);
    const STACK_0: Region = region(Owner::Task(0), 0x2000_1000, 0x400, Access::ReadWrite);
    const STACK_1: Region = region(Owner::Task(1), 0x2000_1400, 0x400, Access::ReadWrite);
    const REGIONS: [Region; 3] = [KERNEL, STACK_0, STACK_1];

    /// Whether a configuration without channels is valid.
    fn validate(tasks: &[TaskConfig], regions: &[Region]) -> bool {
        super::validate(tasks, regions, &[])
    }

    /// The valid configuration with one more region.
    fn with(extra: Region) -> [Region; 4] {
        [KERNEL, STACK_0, STACK_1, extra]
    }

    // TESTS: REQ-CFG-001
    #[test]
    fn separate_regions_are_valid() {
        assert!(validate(&TASKS, &REGIONS));
        assert!(validate(&[], &[]));
    }

    // TESTS: REQ-CFG-001
    #[test]
    fn a_region_must_exist_and_have_an_owner_that_exists() {
        let empty = region(Owner::Task(0), 0x3000_0000, 0, Access::ReadOnly);
        assert!(!validate(&TASKS, &with(empty)));
        let past_the_end = region(Owner::Task(0), 0xFFFF_FF00, 0x101, Access::ReadOnly);
        assert!(!validate(&TASKS, &with(past_the_end)));
        let up_to_the_end = region(Owner::Task(0), 0xFFFF_FF00, 0x100, Access::ReadOnly);
        assert!(validate(&TASKS, &with(up_to_the_end)));
        let of_nobody = region(Owner::Task(2), 0x3000_0000, 0x100, Access::ReadOnly);
        assert!(!validate(&TASKS, &with(of_nobody)));
        // Also where it meets shared memory of a task that does exist.
        let mut regions = [KERNEL, STACK_0, STACK_1, shared(of_nobody), KERNEL];
        regions[4] = shared(region(
            Owner::Task(0),
            0x3000_0000,
            0x100,
            Access::ReadWrite,
        ));
        assert!(!validate(&TASKS, &regions));
    }

    // TESTS: REQ-CFG-001
    #[test]
    fn no_task_reaches_into_the_kernel_or_into_another_task() {
        let into_kernel = region(Owner::Task(1), 0x2000_0FFF, 0x10, Access::ReadOnly);
        assert!(!validate(&TASKS, &with(into_kernel)));
        let last_byte_of_stack_0 = region(Owner::Task(1), 0x2000_13FF, 1, Access::ReadOnly);
        assert!(!validate(&TASKS, &with(last_byte_of_stack_0)));
        let next_to_the_stacks = region(Owner::Task(1), 0x2000_1800, 0x100, Access::ReadOnly);
        assert!(validate(&TASKS, &with(next_to_the_stacks)));
        // Marking it shared is not enough: the other side must agree.
        assert!(!validate(&TASKS, &with(shared(last_byte_of_stack_0))));
        // The kernel shares nothing.
        let mut regions = with(shared(into_kernel));
        regions[0] = shared(KERNEL);
        assert!(!validate(&TASKS, &regions));
    }

    // TESTS: REQ-CFG-001
    #[test]
    fn a_task_may_overlap_its_own_regions() {
        let within_own_stack = region(Owner::Task(1), 0x2000_1500, 0x100, Access::ReadOnly);
        assert!(validate(&TASKS, &with(within_own_stack)));
    }

    // TESTS: REQ-CFG-006
    #[test]
    fn no_memory_is_written_through_one_region_and_executed_through_another() {
        // Within one task: over its stack, and next to it.
        let over_own_stack = |access| region(Owner::Task(1), 0x2000_1500, 0x100, access);
        assert!(!validate(
            &TASKS,
            &with(over_own_stack(Access::ReadExecute))
        ));
        assert!(validate(&TASKS, &with(over_own_stack(Access::ReadWrite))));
        let beside = region(Owner::Task(1), 0x2000_1800, 0x100, Access::ReadExecute);
        assert!(validate(&TASKS, &with(beside)));

        // Between tasks, whichever is the more critical and whichever comes
        // first in the table.
        let buffer = |tid, access| shared(region(Owner::Task(tid), 0x2000_2000, 0x100, access));
        let both = |first, second| {
            let mut regions = [KERNEL, STACK_0, STACK_1, KERNEL, KERNEL];
            regions[3] = first;
            regions[4] = second;
            validate(&TASKS, &regions)
        };
        let (write, execute) = (Access::ReadWrite, Access::ReadExecute);
        assert!(both(buffer(0, write), buffer(1, Access::ReadOnly)));
        assert!(!both(buffer(0, write), buffer(1, execute)));
        assert!(!both(buffer(1, execute), buffer(0, write)));
        assert!(both(buffer(0, execute), buffer(1, execute)));
    }

    // TESTS: REQ-CFG-001
    #[test]
    fn shared_memory_is_writable_only_from_the_more_critical_side() {
        let buffer = |tid, access| shared(region(Owner::Task(tid), 0x2000_2000, 0x100, access));
        let both = |of_0, of_1| {
            let mut regions = [KERNEL, STACK_0, STACK_1, KERNEL, KERNEL];
            regions[3] = buffer(0, of_0);
            regions[4] = buffer(1, of_1);
            validate(&TASKS, &regions)
        };
        // Task 0 is the more critical one.
        assert!(both(Access::ReadWrite, Access::ReadOnly));
        assert!(both(Access::ReadOnly, Access::ReadOnly));
        assert!(both(Access::ReadExecute, Access::ReadExecute));
        assert!(!both(Access::ReadOnly, Access::ReadWrite));
        assert!(!both(Access::ReadWrite, Access::ReadWrite));

        // Tasks of equal criticality may both write.
        let equals = [task(0, 1, 1), task(1, 1, 2)];
        let regions = [
            KERNEL,
            STACK_0,
            STACK_1,
            buffer(0, Access::ReadWrite),
            buffer(1, Access::ReadWrite),
        ];
        assert!(validate(&equals, &regions));
    }

    // TESTS: REQ-CFG-002
    #[test]
    fn a_stack_is_private_writable_memory_of_its_task() {
        let stack_of =
            |tasks: [TaskConfig; 2], stack_1: Region| validate(&tasks, &[KERNEL, STACK_0, stack_1]);
        assert!(stack_of(TASKS, STACK_1));
        // Not a region at all, the kernel's, or another task's.
        assert!(!stack_of([TASKS[0], task(1, 1, 3)], STACK_1));
        assert!(!stack_of([TASKS[0], task(1, 1, 0)], STACK_1));
        assert!(!stack_of([TASKS[0], task(1, 1, 1)], STACK_1));
        // Not writable, or shared.
        let read_only = Region {
            access: Access::ReadOnly,
            ..STACK_1
        };
        assert!(!stack_of(TASKS, read_only));
        let executable = Region {
            access: Access::ReadExecute,
            ..STACK_1
        };
        assert!(!stack_of(TASKS, executable));
        assert!(!stack_of(TASKS, shared(STACK_1)));
    }

    // TESTS: REQ-CFG-009
    #[test]
    fn a_fault_stops_or_restarts_no_more_critical_task() {
        let with = |first: OnFault, second: OnFault| {
            let tasks = [
                TaskConfig {
                    on_fault: first,
                    depth: 0,
                    budget: None,
                    ..task(0, 2, 1)
                },
                TaskConfig {
                    on_fault: second,
                    depth: 0,
                    budget: None,
                    ..task(1, 1, 2)
                },
            ];
            validate(&tasks, &REGIONS)
        };
        let report = |to| OnFault::Report { to, bits: 1 };
        // The fault of the most critical task may mean the safe state; that
        // of a less critical task may not.
        assert!(with(OnFault::Halt, OnFault::Stop));
        assert!(!with(OnFault::Stop, OnFault::Halt));
        assert!(!with(OnFault::Halt, OnFault::Halt));
        // A supervisor is at least as critical as the task, and exists.
        assert!(with(OnFault::Stop, report(0)));
        assert!(with(OnFault::Halt, report(0)));
        assert!(!with(report(1), OnFault::Stop));
        assert!(with(report(0), report(1)));
        assert!(!with(OnFault::Stop, report(2)));
        assert!(!with(report(usize::MAX), OnFault::Stop));

        // Among equally critical tasks, each may mean the safe state and
        // each may supervise the other.
        let equals = |first: OnFault, second: OnFault| {
            let tasks = [
                TaskConfig {
                    on_fault: first,
                    depth: 0,
                    budget: None,
                    ..task(0, 1, 1)
                },
                TaskConfig {
                    on_fault: second,
                    depth: 0,
                    budget: None,
                    ..task(1, 1, 2)
                },
            ];
            validate(&tasks, &REGIONS)
        };
        assert!(equals(OnFault::Halt, OnFault::Halt));
        assert!(equals(report(1), report(0)));
    }

    // TESTS: REQ-CFG-012
    #[test]
    fn a_budget_is_more_than_nothing_and_no_more_than_its_period() {
        let with = |ticks, period| {
            let budget = Some(Budget { ticks, period });
            let tasks = [TASKS[0], TaskConfig { budget, ..TASKS[1] }];
            validate(&tasks, &REGIONS)
        };
        assert!(with(1, 1));
        assert!(with(30, 100));
        assert!(with(u64::MAX, u64::MAX));
        assert!(!with(0, 100));
        assert!(!with(0, 0));
        assert!(!with(101, 100));
    }

    // TESTS: REQ-CFG-003
    #[test]
    fn a_less_critical_task_is_never_more_urgent() {
        let order = |tasks: [TaskConfig; 2]| validate(&tasks, &REGIONS);
        assert!(order([task(0, 2, 1), task(1, 1, 2)]));
        assert!(order([task(1, 2, 1), task(1, 1, 2)]));
        assert!(!order([task(1, 2, 1), task(0, 1, 2)]));
        // Among equals, any order.
        assert!(order([task(1, 1, 1), task(0, 1, 2)]));
    }

    // TESTS: REQ-CFG-007
    #[test]
    fn a_task_sends_only_to_a_more_urgent_task() {
        let sends = |tasks: [TaskConfig; 2], from, to| {
            super::validate(&tasks, &REGIONS, &[Channel { from, to }])
        };
        // Task 1 is less urgent than task 0.
        assert!(sends(TASKS, 1, 0));
        assert!(!sends(TASKS, 0, 1));
        // As urgent is not enough.
        assert!(!sends([task(1, 2, 1), task(1, 1, 2)], 1, 0));
        // The receiver is then no less critical: the other way round, the
        // tasks alone are refused.
        assert!(!sends([task(0, 1, 1), task(1, 2, 2)], 1, 0));
        assert!(!validate(&[task(0, 1, 1), task(1, 2, 2)], &REGIONS));
        // No task sends to itself, or to or from a task that does not exist.
        assert!(!sends(TASKS, 0, 0));
        assert!(!sends(TASKS, 1, 2));
        assert!(!sends(TASKS, 2, 0));
    }

    // TESTS: REQ-CFG-007
    #[test]
    fn every_channel_is_checked() {
        let good = Channel { from: 1, to: 0 };
        let bad = Channel { from: 0, to: 1 };
        assert!(channels_valid(&TASKS, &[]));
        assert!(channels_valid(&TASKS, &[good, good]));
        for channels in [[bad, good, good], [good, bad, good], [good, good, bad]] {
            assert!(!channels_valid(&TASKS, &channels));
            assert!(!super::validate(&TASKS, &REGIONS, &channels));
        }
        // Valid channels do not make up for regions or tasks that are not.
        assert!(!super::validate(&TASKS, &[KERNEL], &[good]));
    }

    // TESTS: REQ-CTX-002
    #[test]
    fn a_stack_holds_what_lies_between_its_ends() {
        let holds = |low, high| stack_holds(&TASKS, &REGIONS, 0, low, high);
        // All of it, part of it, and a position at either end.
        assert!(holds(0x2000_1000, 0x2000_1400));
        assert!(holds(0x2000_1200, 0x2000_1220));
        assert!(holds(0x2000_1000, 0x2000_1000));
        assert!(holds(0x2000_1400, 0x2000_1400));
        // Reaching out of it at either end, by one byte.
        assert!(!holds(0x2000_0FFF, 0x2000_1400));
        assert!(!holds(0x2000_1000, 0x2000_1401));
        assert!(!holds(0x2000_0FFF, 0x2000_0FFF));
        assert!(!holds(0x2000_1401, 0x2000_1401));
        // A range that ends before it starts is no range.
        assert!(!holds(0x2000_1200, 0x2000_11FF));
        // Addresses beyond the address space are not confused with others.
        assert!(!holds(0x1_2000_1000, 0x1_2000_1400));
    }

    // TESTS: REQ-CTX-002
    #[test]
    fn a_stack_is_the_stack_of_one_task() {
        let (low, high) = (0x2000_1000, 0x2000_1020);
        assert!(stack_holds(&TASKS, &REGIONS, 0, low, high));
        assert!(!stack_holds(&TASKS, &REGIONS, 1, low, high));
        assert!(stack_holds(&TASKS, &REGIONS, 1, 0x2000_1400, 0x2000_1420));
        // A task that does not exist has no stack, and neither has a task
        // whose stack is not in the table.
        assert!(!stack_holds(&TASKS, &REGIONS, 2, low, high));
        assert!(!stack_holds(&[task(0, 0, 3)], &REGIONS, 0, low, high));
        assert!(stack_holds(
            &[task(0, 0, 2)],
            &REGIONS,
            0,
            0x2000_1400,
            0x2000_1420
        ));
    }

    // TESTS: REQ-CTX-002
    #[test]
    fn a_stack_may_end_where_the_address_space_ends() {
        let top = [region(
            Owner::Task(0),
            0xFFFF_FF00,
            0x100,
            Access::ReadWrite,
        )];
        let tasks = [task(0, 0, 0)];
        assert!(stack_holds(&tasks, &top, 0, 0xFFFF_FFE0, 0x1_0000_0000));
        assert!(!stack_holds(&tasks, &top, 0, 0xFFFF_FFE0, 0x1_0000_0001));
    }
}
