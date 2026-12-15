//! Checks of the checks: faults are seeded on purpose, and each must be
//! caught. A check that cannot fail proves nothing.
//!
//! - A gap or a new axiom in a proof must fail the Lean build, and so must a
//!   specification that calls the code it specifies.
//! - A fault in the code that only runs on a board (assembly, timer
//!   registers) must fail a scenario.
//! - A kernel that takes much more stack, or whose stack has no bound,
//!   must fail the check of the stack (`cargo xtask stack`).
//! - A fault that only a changed bit in memory brings out must fail the
//!   injection of faults (`cargo xtask inject`), and so must a stack bound
//!   that is too small.
//! - A fault in the Rust code that runs on the development machine must
//!   fail a test (`cargo-mutants` seeds these).
//!
//! All of this works on copies below `target/deep`; the repository itself is
//! never changed. It takes several minutes, so `cargo xtask ci` leaves it
//! out and `cargo xtask deep` runs it: its four parts as one stage, at the
//! same time where `DERTOS_JOBS` allows it. With that set to a number, that
//! many faults are also tried at once, each in a copy of its own, which
//! takes that many times the room on the disk.

use std::fs;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::{
    BOARDS, Check, DEVICE_CRATES, JOBS, MIRI_TESTED, Result, SAFE_TESTED, each, git_limit, jobs,
    root, run,
};

const COPIES_DIR: &str = "target/deep";

/// A fault to seed: `original`, which occurs exactly once in `file`, is
/// replaced by `seeded`.
struct Fault {
    about: &'static str,
    file: &'static str,
    original: &'static str,
    seeded: &'static str,
}

/// Faults in the proofs, with what the audit must say about each.
const PROOF_FAULTS: &[(Fault, &str)] = &[
    (
        Fault {
            about: "a theorem with a gap in its proof",
            file: "DeRTOS/Proofs/Sched.lean",
            original: "",
            seeded: "\ntheorem seeded_gap : (1 : Nat) = 2 := by sorry\n",
        },
        "axiom audit: seeded_gap depends on sorryAx",
    ),
    (
        Fault {
            about: "a theorem that rests on a new axiom",
            file: "DeRTOS/Proofs/Sched.lean",
            original: "",
            seeded: "\naxiom seeded_axiom : (1 : Nat) = 2\n\
                     theorem seeded_gap : (1 : Nat) = 2 := seeded_axiom\n",
        },
        "axiom audit: seeded_gap depends on seeded_axiom",
    ),
    (
        Fault {
            about: "a specification that calls the code it specifies",
            file: "DeRTOS/Spec/Sched.lean",
            original: "",
            seeded: "\ndef seeded_specification (tasks : Aeneas.Std.Slice dertos_core.task.Task) : Prop :=\n  \
                     dertos_core.sched.pick_next tasks = .ok none\n",
        },
        "specification audit: seeded_specification uses dertos_core.sched.pick_next",
    ),
];

const KERNEL: &str = "crates/dertos-kernel/src/lib.rs";
const TWICE: &str = "crates/dertos-kernel/src/twice.rs";
const BOARD: &str = "boards/qemu/src/lib.rs";
const MPU_REGISTERS: &str = "crates/dertos-arch-cortex-m/src/mpu/registers.rs";
const MPU_V7: &str = "crates/dertos-arch-cortex-m/src/mpu/v7.rs";
const MPU_V8: &str = "crates/dertos-arch-cortex-m/src/mpu/v8.rs";
const PMP: &str = "crates/dertos-arch-riscv32/src/pmp.rs";
const USER: &str = "crates/dertos-user/src/lib.rs";
const CONFIG: &str = "crates/dertos-config/src/lib.rs";
const BOOT: &str = "crates/dertos-boot/src/lib.rs";
const FIRST_STAGE: &str = "boards/qemu/src/bin/first.rs";
const CORTEX_M_TRAP: &str = "crates/dertos-arch-cortex-m/src/trap.rs";
const CORTEX_M_CLOCK: &str = "crates/dertos-arch-cortex-m/src/systick/clock.rs";
const RISCV_TRAP: &str = "crates/dertos-arch-riscv32/src/trap.rs";
const RISCV_CLOCK: &str = "crates/dertos-arch-riscv32/src/clint.rs";
const NVIC: &str = "crates/dertos-arch-cortex-m/src/nvic/registers.rs";
const PLIC: &str = "crates/dertos-arch-riscv32/src/plic/registers.rs";

/// Faults in the code that only runs on a board, with the board whose
/// scenarios must then fail.
const SHELL_FAULTS: &[(Fault, &str)] = &[
    (
        Fault {
            about: "The first stage starts a system whose images are not the ones listed",
            file: BOOT,
            original: "            return Err(Refusal::Image);\n",
            seeded: "            continue;\n",
        },
        "mps2-an505",
    ),
    (
        Fault {
            about: "The first stage starts a system whose list is not signed",
            file: BOOT,
            original: "|| !lms::verify(key, list, signature) {",
            seeded: "|| (!lms::verify(key, list, signature) && key.is_empty()) {",
        },
        "riscv32-virt",
    ),
    (
        Fault {
            about: "The first stage takes the images of a system from outside its place",
            file: FIRST_STAGE,
            original: "        if start < list || start.checked_add(length)? > end {\n            return None;\n        }\n",
            seeded: "",
        },
        "mps2-an505",
    ),
    (
        Fault {
            about: "The first stage does not take back what a system has left for it",
            file: "boards/qemu/update/src/lib.rs",
            original: "    write(WANTED, 0);\n    write(GOOD, 0);\n",
            seeded: "",
        },
        "mps2-an386",
    ),
    (
        Fault {
            about: "The first stage does not keep which version is on trial",
            file: "crates/dertos-boot/src/pages.rs",
            original: "        kept.trial,\n        number,\n        check([kept.least, kept.trial, number]),",
            seeded: "        0,\n        number,\n        check([kept.least, 0, number]),",
        },
        "riscv32-virt",
    ),
    (
        Fault {
            about: "Cortex-M: a kernel that the first stage starts takes its traps from the first stage",
            file: "crates/dertos-arch-cortex-m/src/first.rs",
            original: "    str r0, [r1]\n",
            seeded: "",
        },
        "mps2-an386",
    ),
    (
        Fault {
            about: "Cortex-M: a task resumes in privileged mode",
            file: CORTEX_M_TRAP,
            original: "    movs r0, #1\n    msr control, r0\n",
            seeded: "    movs r0, #0\n    msr control, r0\n",
        },
        "mps2-an505",
    ),
    (
        Fault {
            about: "Cortex-M: a task switch loses a register",
            file: CORTEX_M_TRAP,
            original: "    mvn lr, #2 ",
            seeded: "    mov r6, #0\n    mvn lr, #2 ",
        },
        "mps2-an386",
    ),
    (
        Fault {
            about: "Cortex-M: a task resumes on the stack of the task before it",
            file: CORTEX_M_TRAP,
            original: "    msr psp, r1\n",
            seeded: "",
        },
        "mps2-an505",
    ),
    (
        Fault {
            about: "A task that traps with its stack pointer outside its stack is not stopped",
            file: KERNEL,
            original: "if !stack_holds(config, regions, tid, stack.start, stack.end)",
            seeded: "if false",
        },
        "riscv32-virt",
    ),
    (
        Fault {
            about: "The regions of the first task are loaded for every task",
            file: BOARD,
            original: "protection.get(tid).and_then(Twice::get)",
            seeded: "protection.get(tid.saturating_sub(tid)).and_then(Twice::get)",
        },
        "riscv32-virt",
    ),
    (
        Fault {
            about: "Cortex-M: memory protection is not switched on",
            file: MPU_REGISTERS,
            original: "            core::ptr::write_volatile(CTRL, CTRL_ON);",
            seeded: "            core::ptr::write_volatile(CTRL, CTRL_OFF);",
        },
        "mps2-an386",
    ),
    (
        Fault {
            about: "Cortex-M: a system call that faulted is taken for one of the next task",
            file: CORTEX_M_TRAP,
            original: "    bic r1, r1, #0x8000         @ SVCALLPENDED\n",
            seeded: "",
        },
        "mps2-an505",
    ),
    (
        Fault {
            about: "ARMv8-M: a region reaches one step further than asked",
            file: MPU_V8,
            original: "rlar: (last & ADDR_MASK)",
            seeded: "rlar: (last.wrapping_add(GRANULE) & ADDR_MASK)",
        },
        "mps2-an505",
    ),
    (
        Fault {
            about: "ARMv7-M: a task can execute what it can write",
            file: MPU_V7,
            original: "Access::ReadWrite => RASR_READ_WRITE | RASR_EXECUTE_NEVER,",
            seeded: "Access::ReadWrite => RASR_READ_WRITE,",
        },
        "mps2-an386",
    ),
    (
        Fault {
            about: "ARMv7-M: a region is twice as large as asked",
            file: MPU_V7,
            original: "let size_field = size.trailing_zeros().checked_sub(1)?;",
            seeded: "let size_field = size.trailing_zeros();",
        },
        "mps2-an386",
    ),
    (
        Fault {
            about: "Cortex-M: the variables of a task are not given their first values",
            file: USER,
            original: "    ldr r3, [r2], #4\n    str r3, [r0], #4\n    b 3b\n4:  b dertos_task_main",
            seeded: "    ldr r3, [r2], #4\n    adds r0, r0, #4\n    b 3b\n4:  b dertos_task_main",
        },
        "mps2-an505",
    ),
    (
        Fault {
            about: "RISC-V: the variables of a task are not given their first values",
            file: USER,
            original: "    sw t3, 0(t0)\n    addi t0, t0, 4\n    addi t2, t2, 4\n    j 3b\n4:  tail",
            seeded: "    addi t0, t0, 4\n    addi t2, t2, 4\n    j 3b\n4:  tail",
        },
        "riscv32-virt",
    ),
    (
        Fault {
            about: "Cortex-M: the other variables of a task are not set to zero",
            file: USER,
            original: "    str r2, [r0], #4\n    b 1b\n",
            seeded: "    adds r0, r0, #4\n    b 1b\n",
        },
        "mps2-an386",
    ),
    (
        Fault {
            about: "RISC-V: the other variables of a task are not set to zero",
            file: USER,
            original: "    sw zero, 0(t0)\n    addi t0, t0, 4\n    j 1b\n",
            seeded: "    addi t0, t0, 4\n    j 1b\n",
        },
        "riscv32-virt",
    ),
    (
        Fault {
            about: "RISC-V: a task can execute what it can write",
            file: PMP,
            original: "Access::ReadWrite => READ | WRITE,",
            seeded: "Access::ReadWrite => READ | WRITE | EXECUTE,",
        },
        "riscv32-virt",
    ),
    (
        Fault {
            about: "RISC-V: a region is twice as large as asked",
            file: PMP,
            original: "size.checked_sub(1)? >> 3",
            seeded: "size.checked_sub(1)? >> 2",
        },
        "riscv32-virt",
    ),
    (
        Fault {
            about: "Cortex-M: a fault is taken for a timer interrupt",
            file: CORTEX_M_TRAP,
            original: "    movs r0, #2\n    @ fall through",
            seeded: "    movs r0, #1\n    @ fall through",
        },
        "mps2-an505",
    ),
    (
        Fault {
            about: "Cortex-M: the clock misses that the timer has expired",
            file: CORTEX_M_CLOCK,
            original: "elapsed(self.period, current, status & CSR_WRAPPED != 0)",
            seeded: "elapsed(self.period, current, false)",
        },
        "mps2-an386",
    ),
    (
        Fault {
            about: "RISC-V: a task resumes in machine mode",
            file: RISCV_TRAP,
            original: "    csrc mstatus, t0            # previous privilege: user",
            seeded: "    csrs mstatus, t0            # previous privilege: user",
        },
        "riscv32-virt",
    ),
    (
        Fault {
            about: "RISC-V: the idle loop runs with interrupts off",
            file: RISCV_TRAP,
            original: "    li t0, 0x1880\n",
            seeded: "    li t0, 0x1800\n",
        },
        "riscv32-virt",
    ),
    (
        Fault {
            about: "RISC-V: a register is restored from the wrong place",
            file: RISCV_TRAP,
            original: "    lw x6, 20(sp)\n",
            seeded: "    lw x6, 24(sp)\n",
        },
        "riscv32-virt",
    ),
    (
        Fault {
            about: "RISC-V: a register is not saved",
            file: RISCV_TRAP,
            original: "    sw x19, 72(sp)\n",
            seeded: "",
        },
        "riscv32-virt",
    ),
    (
        Fault {
            about: "RISC-V: a system call is repeated instead of returned from",
            file: RISCV_TRAP,
            original: "    addi t0, t0, 4 ",
            seeded: "    addi t0, t0, 0 ",
        },
        "riscv32-virt",
    ),
    (
        Fault {
            about: "A message that failed is taken for answered",
            file: USER,
            original: "(status == OK).then_some(answer)",
            seeded: "Some(answer)",
        },
        "mps2-an505",
    ),
    (
        Fault {
            about: "The kernel takes every image for intact",
            file: KERNEL,
            original: "} else if sum == word(room.wrapping_add(4)) {",
            seeded: "} else if sum == word(room.wrapping_add(4)) || read == 0 {",
        },
        "riscv32-virt",
    ),
    (
        Fault {
            about: "The build writes the checksum of an image the wrong way round",
            file: CONFIG,
            original: "Ok([l0, l1, l2, l3, s0, s1, s2, s3])",
            seeded: "Ok([l0, l1, l2, l3, s3, s2, s1, s0])",
        },
        "mps2-an386",
    ),
    (
        Fault {
            about: "RISC-V: kernel time counts what the machine did before the kernel started",
            file: BOARD,
            original: "clock.restart();",
            seeded: "let _ = clock.now();",
        },
        "riscv32-virt",
    ),
    (
        Fault {
            about: "A task takes every message to be from the first task",
            file: USER,
            original: "        Received::Message { from, message }\n",
            seeded: "        Received::Message { from: from.saturating_sub(from), message }\n",
        },
        "riscv32-virt",
    ),
    (
        Fault {
            about: "Notifications are taken for a message",
            file: USER,
            original: "if status == NOTIFIED {",
            seeded: "if status == NOTIFIED && from != 0 {",
        },
        "mps2-an386",
    ),
    (
        Fault {
            about: "A task sets one notification more than it was asked to",
            file: USER,
            original: "[bits, 0, 0, 0]",
            seeded: "[bits | 1, 0, 0, 0]",
        },
        "mps2-an505",
    ),
    (
        Fault {
            about: "Cortex-M: the last word of a message is not read back",
            file: USER,
            original: r#"inout("r11") fourth"#,
            seeded: r#"in("r11") fourth, lateout("r11") _"#,
        },
        "mps2-an386",
    ),
    (
        Fault {
            about: "RISC-V: the last word of a message is not read back",
            file: USER,
            original: r#"inout("a5") fourth"#,
            seeded: r#"in("a5") fourth, lateout("a5") _"#,
        },
        "riscv32-virt",
    ),
    (
        Fault {
            about: "RISC-V: the alarm is set two milliseconds late",
            file: RISCV_CLOCK,
            original: "let wake_at = wake_at.unwrap_or(u64::MAX);",
            seeded: "let wake_at = wake_at.unwrap_or(u64::MAX).saturating_add(20_000);",
        },
        "riscv32-virt",
    ),
    (
        Fault {
            about: "Cortex-M: an interrupt is not held back",
            file: NVIC,
            original: "        unsafe { core::ptr::write_volatile(ICER.add(register), bit) };\n",
            seeded: "",
        },
        "mps2-an505",
    ),
    (
        Fault {
            about: "Cortex-M: an interrupt that was taken back comes once more",
            file: NVIC,
            original: "            core::ptr::write_volatile(ICPR.add(register), bit);\n",
            seeded: "",
        },
        "mps2-an386",
    ),
    (
        Fault {
            about: "RISC-V: an interrupt is not held back",
            file: PLIC,
            original: "        (line != 0).then_some(line)",
            seeded: "        // SAFETY: seeded.\n        \
                     unsafe { self.base.byte_add(CLAIM).write_volatile(line) };\n        \
                     (line != 0).then_some(line)",
        },
        "riscv32-virt",
    ),
    (
        Fault {
            about: "RISC-V: an interrupt is not let through again",
            file: PLIC,
            original: "            self.base.byte_add(CLAIM).write_volatile(line);\n",
            seeded: "",
        },
        "riscv32-virt",
    ),
    (
        Fault {
            about: "RISC-V: the interrupts of devices are off",
            file: RISCV_TRAP,
            original: "    li t0, 0x880\n",
            seeded: "    li t0, 0x80\n",
        },
        "riscv32-virt",
    ),
    (
        Fault {
            about: "No interrupt is ever let through",
            file: BOARD,
            original: "        read(self.lines).enable(line);\n",
            seeded: "        let _ = line;\n",
        },
        "mps2-an386",
    ),
    (
        Fault {
            about: "mps2-an505: no task reaches the devices",
            file: BOARD,
            original: "            unsafe { core::ptr::write_volatile(register as *mut u32, bits) };\n",
            seeded: "            let _ = (register, bits);\n",
        },
        "mps2-an505",
    ),
    (
        Fault {
            about: "A task lets the interrupt next to its own through",
            file: USER,
            original: "[line, 0, 0, 0]",
            seeded: "[line.wrapping_add(1), 0, 0, 0]",
        },
        "riscv32-virt",
    ),
    (
        Fault {
            about: "A supervisor restarts the task next to the one it names",
            file: USER,
            original: "syscall(SYS_RESTART, task, [0; 4]);",
            seeded: "syscall(SYS_RESTART, task.wrapping_add(1), [0; 4]);",
        },
        "mps2-an505",
    ),
    (
        Fault {
            about: "A task that is restarted continues where it faulted",
            file: KERNEL,
            original: "Some(context) => self.save(task, context),",
            seeded: "Some(_) => {}",
        },
        "riscv32-virt",
    ),
    (
        Fault {
            about: "The fault of a task that means the safe state stops only the task",
            file: KERNEL,
            original: "Effect::Halt => self.board.halt(Halt::TaskFault),",
            seeded: "Effect::Halt => return,",
        },
        "mps2-an386",
    ),
    (
        Fault {
            about: "The board is not told how deep the machine may sleep",
            file: KERNEL,
            original: "            self.board.idle(depth);\n",
            seeded: "            let _ = depth;\n",
        },
        "mps2-an505",
    ),
    (
        Fault {
            about: "A device of a task does not limit how deep the machine sleeps",
            file: "crates/dertos-config/src/lib.rs",
            original: "                depth = depth.min(device.depth);\n",
            seeded: "                depth = depth.min(usize::MAX);\n",
        },
        "riscv32-virt",
    ),
    (
        Fault {
            about: "What a task says about waking does not limit how deep the machine sleeps",
            file: "crates/dertos-config/src/lib.rs",
            original: "task.latency.is_none_or(|longest| **wake <= longest)",
            seeded: "task.latency.is_none_or(|_| **wake <= u32::MAX)",
        },
        "mps2-an386",
    ),
    (
        Fault {
            about: "The timer is not set for the next check of the images",
            file: KERNEL,
            original: "let check_at = (check_at != NEVER.every).then_some(check_at);",
            seeded: "let check_at: Option<u64> = None;",
        },
        "riscv32-virt",
    ),
    (
        Fault {
            about: "The kernel forgets what the tasks have left of their budgets",
            file: KERNEL,
            original: "kept.set(Kept::new(task.state, task.pending, task.left, task.until));",
            seeded: "kept.set(Kept::new(task.state, task.pending, 0, 0));",
        },
        "mps2-an505",
    ),
    (
        Fault {
            about: "The budget of a task is as long as its period",
            file: "crates/dertos-config/src/lib.rs",
            original: "ticks: ticks(budget.time),",
            seeded: "ticks: ticks(budget.period),",
        },
        "riscv32-virt",
    ),
    (
        Fault {
            about: "The library for tasks passes the halves of a time limit the wrong way round",
            file: "crates/dertos-user/src/lib.rs",
            original: "let time = [until as u32, (until >> 32) as u32, 0, 0];",
            seeded: "let time = [(until >> 32) as u32, until as u32, 0, 0];",
        },
        "mps2-an505",
    ),
];

/// Faults that no scenario brings out, because a scenario changes no
/// memory: each with a board on which `cargo xtask inject` must fail. The
/// second is a fault of the check of the kernel's stack: its bound is then
/// less than what a run uses.
const INJECTED_FAULTS: &[(Fault, &str)] = &[
    (
        Fault {
            about: "A failure that the hardware reports is taken for a fault of the task that runs",
            file: "boards/qemu/src/lib.rs",
            original: "        #[unsafe(no_mangle)]\n        extern \"C\" fn dertos_nmi() {",
            seeded: "        extern \"C\" fn dertos_nmi() {",
        },
        "mps2-an505",
    ),
    (
        Fault {
            about: "The two copies of what the kernel keeps are not compared",
            file: TWICE,
            original: "(self.not == self.is.mirror()).then_some(self.is)",
            seeded: "Some(self.is)",
        },
        "mps2-an386",
    ),
    (
        Fault {
            about: "Cortex-M: a region that no task uses may be on",
            file: MPU_REGISTERS,
            original: "None => second & ENABLED == 0,",
            seeded: "None => second & ENABLED <= ENABLED,",
        },
        "mps2-an505",
    ),
    (
        Fault {
            about: "Cortex-M: a changed priority of an interrupt line goes unnoticed",
            file: "crates/dertos-arch-cortex-m/src/settings.rs",
            original: "sum(registers.chain(priorities))",
            seeded: "sum(registers.chain(priorities.take(0)))",
        },
        "mps2-an386",
    ),
    (
        Fault {
            about: "RISC-V: the regions that the protection unit holds are not compared",
            file: "crates/dertos-arch-riscv32/src/pmp/csr.rs",
            original: "*self == Self { config, addresses } && others == 0",
            seeded: "(*self == Self { config, addresses } || others == 0) && others == 0",
        },
        "riscv32-virt",
    ),
    (
        Fault {
            about: "A changed image that is found while the system runs halts nothing",
            file: KERNEL,
            original: "Part::Changed => self.board.halt(Halt::BadImage),",
            seeded: "Part::Changed => (0, 0, NONE),",
        },
        "mps2-an505",
    ),
    (
        Fault {
            about: "Only the first image is checked again while the system runs",
            file: KERNEL,
            original: "(there(next).map_or(0, |_| next), 0, NONE)",
            seeded: "(there(next).map_or(0, |_| 0), 0, NONE)",
        },
        "mps2-an386",
    ),
    (
        Fault {
            about: "The stack bound leaves out what `sub` takes from the stack pointer",
            file: "xtask/src/stack.rs",
            original: r#""sub" | "subw" | "subs" => lowered(by().and_then(i64::checked_neg)),"#,
            seeded: r#""sub" | "subw" | "subs" => Ok(0),"#,
        },
        "mps2-an386",
    ),
];

/// A fault that the pinned compiler makes wrong code of for RISC-V, and
/// `cargo xtask hoisted` must fail: on that board the scenarios then print
/// 2048 where the others print 9223372036854777856.
const HOISTED_FAULTS: &[(Fault, &str)] = &[(
    Fault {
        about: "A multiplication that the compiler gets wrong for RISC-V",
        file: "crates/dertos-semihosting/src/lib.rs",
        original: "let mut rest = number;",
        seeded: "let mut rest = number.wrapping_mul(0x8000_0000_0000_0800) \
                 ^ (number >> 7).wrapping_mul(0x8000_0000_0000_0800);",
    },
    "riscv32-virt",
)];

/// A fault that the Rust of Ferrocene cannot build, and `cargo xtask
/// qualifiable` must fail: the kernel uses a function of the library that
/// came with Rust 1.98. Only the build matters; the scenarios are not run.
const QUALIFIABLE_FAULTS: &[(Fault, &str)] = &[(
    Fault {
        about: "The kernel uses a function newer than the Rust of Ferrocene",
        file: KERNEL,
        original: "self.current.set(decision.run.unwrap_or(IDLE));",
        seeded: "self.current.set(decision.run.map_or_default(|run| run));",
    },
    "mps2-an505",
)];

/// Uses of the library that Ferrocene does not certify, and `cargo xtask
/// certified` must fail.
const CERTIFIED_FAULTS: &[(Fault, &str)] = &[
    (
        Fault {
            about: "The kernel uses an iterator adapter that is not certified",
            file: KERNEL,
            original: "(Some(due), Some(check_at)) => Some(due.min(check_at)),",
            seeded: "(Some(due), Some(check_at)) => [Some(due), Some(check_at)].into_iter().flatten().min(),",
        },
        "mps2-an505",
    ),
    (
        Fault {
            about: "Printing divides a 64-bit number",
            file: "crates/dertos-semihosting/src/lib.rs",
            original: "rest = rest.wrapping_sub(power);",
            seeded: "rest = rest.wrapping_sub(power) % (power | 1);",
        },
        "mps2-an386",
    ),
];

/// Faults in the tests of the constructs of the language, and
/// `cargo xtask constructs` must fail. The board is only built for.
const CONSTRUCT_FAULTS: &[(Fault, &str)] = &[
    (
        Fault {
            about: "A construct of the language in the shipped code has no test",
            file: "crates/dertos-constructs/src/lib.rs",
            original: "    (\"Expr::Try\", \"6.5.4\", errors),\n",
            seeded: "",
        },
        "mps2-an505",
    ),
    (
        Fault {
            about: "A construct of the language is not in the test that is named for it",
            file: "crates/dertos-constructs/src/lib.rs",
            original: "(\"Expr::Try\", \"6.5.4\", errors)",
            seeded: "(\"Expr::Try\", \"6.5.4\", texts)",
        },
        "mps2-an505",
    ),
    (
        Fault {
            about: "A test of a construct of the language expects a wrong result",
            file: "crates/dertos-constructs/src/lib.rs",
            original: "&& a * b == 7000",
            seeded: "&& a * b == 7001",
        },
        "mps2-an505",
    ),
];

/// Faults that take the bound from the kernel's stack: each with a board,
/// and `cargo xtask stack` must fail.
const STACK_FAULTS: &[(Fault, &str)] = &[
    (
        Fault {
            about: "A function of the kernel takes 4 KiB more stack",
            file: "crates/dertos-semihosting/src/lib.rs",
            original: "let mut digits = [0_u8; 20];",
            seeded: "let mut digits = [0_u8; 4096];",
        },
        "mps2-an505",
    ),
    (
        Fault {
            about: "The compiler may jump through tables",
            file: ".cargo/config.toml",
            original: r#"rustflags = ["-C", "jump-tables=no"]"#,
            // Not an empty list: the copy lies below the repository, whose
            // own flags cargo puts before those of the copy. The last one
            // counts.
            seeded: r#"rustflags = ["-C", "jump-tables=yes"]"#,
        },
        "riscv32-virt",
    ),
];

/// What `cargo-mutants` does not seed, as patterns for the names it gives
/// its faults.
const NOT_MUTATED: &[&str] = &[
    // The Kani harnesses, which the tests do not build.
    "proofs::",
    // The code that touches the registers of the timer, of memory
    // protection and of the interrupt controller. `SHELL_FAULTS` covers
    // it.
    r"systick/clock\.rs",
    r"clint\.rs",
    r"mpu/registers\.rs",
    r"pmp/csr\.rs",
    r"nvic/registers\.rs",
    r"plic/registers\.rs",
    // The registers of the device's real-time clock, which runs on the
    // device alone: `cargo xtask board` covers it, by hand (ADR 0036).
    r"rtc/clock\.rs",
    // The read of the device's key, which is built for the boards only: the
    // scenario `keys` covers it on every board, and fails with another key
    // (ADR 0047).
    r"replace key -> \[u8; 32\]",
    // Not faults: bits that do not overlap combine to the same value with
    // xor as with or, and of two equal times either is the earliest.
    r"replace \| with \^",
    "replace < with <= in next_deadline",
    // Likewise: of two equal depths either is the least, and the time left
    // is nothing whether the wake-up time is now or has passed.
    "replace < with <= in bound$",
    "replace < with <= in span$",
    // And of two records with the same number, of which the first stage
    // writes none, either is the newest.
    "replace > with >= in newest$",
    // And of two equal times either is the earlier.
    "replace < with <= in expiry$",
    "replace < with <= in sooner$",
    // And in SHA-256 the two parts that `choose` joins have no bit in
    // common, and the three of `majority` joined with or are the majority
    // as well, which is how the model writes it.
    r"replace \^ with \| in choose$",
    r"replace \^ with \| in majority$",
    // An endless loop rather than a wrong result. The proofs show that the
    // loops of the core end.
    r"replace \+= with \*=",
    // Likewise the loop that pads a hash, named by its place: `finish`
    // has other remainders, and a fault in those is one.
    r"sha256\.rs:249:25: replace % with \+ in finish$",
    // No fault either: a trial of the very version that is the oldest that
    // may start changes nothing when it went well.
    r"replace > with >= in went_well$",
];

/// The parts of `cargo xtask deep`, which do not need each other.
pub const PARTS: &[Check] = &[
    (
        "inject",
        "change bits in running systems and report what becomes of them",
        || crate::inject::check(None),
    ),
    (
        "proof-faults",
        "seed faults into the proofs",
        seeded_proof_faults,
    ),
    (
        "shell-faults",
        "seed faults into the code that runs on a board",
        seeded_shell_faults,
    ),
    (
        "rust-faults",
        "seed faults into the code that the tests of the development machine run",
        seeded_rust_faults,
    ),
];

fn seeded_proof_faults() -> Result {
    let proofs = root().join(COPIES_DIR).join("proofs");
    // The copy shares the built libraries (Mathlib and Aeneas's) with the
    // original, and keeps what it has built itself from one run to the next.
    copy_tree(&root().join("proofs"), &proofs, &[".lake"])?;
    let packages = proofs.join(".lake/packages");
    if !packages.exists() {
        fs::create_dir_all(proofs.join(".lake"))?;
        symlink(root().join("proofs/.lake/packages"), packages)?;
    }
    let build = |about: &str| {
        println!("{about} ...");
        outcome(&proofs, "lake", &["build"])
    };

    let (clean, output) = build("the proofs as they are")?;
    if !clean {
        return Err(format!("the copy of the proofs does not build:\n{output}").into());
    }
    for (fault, verdict) in PROOF_FAULTS {
        let original = seed(&proofs, fault)?;
        let result = build(fault.about);
        fs::write(proofs.join(fault.file), original)?;
        let (built, output) = result?;
        if built || !output.contains(verdict) {
            return Err(format!("not caught: {}\n{output}", fault.about).into());
        }
    }
    println!(
        "the proof build caught all {} seeded faults",
        PROOF_FAULTS.len()
    );
    Ok(())
}

/// The copy of the workspace that a worker seeds faults into.
fn copy(worker: usize) -> PathBuf {
    root().join(COPIES_DIR).join(format!("copy{worker}"))
}

fn seeded_shell_faults() -> Result {
    // A copy for each worker, each of which passes as it is.
    let copies: Vec<_> = (0..jobs()).collect();
    each(&copies, |_, worker| {
        let workspace = copy(*worker);
        copy_tree(&root(), &workspace, &["target", ".git", "proofs", "docs"])?;
        for board in BOARDS {
            println!("copy {worker}, {}: the code as it is ...", board.name);
            let (passed, output) = outcome(&workspace, "cargo", &["xtask", "qemu", board.name])?;
            if !passed {
                return Err(format!("the copy fails without a fault:\n{output}").into());
            }
        }
        Ok(())
    })?;
    caught_all(SHELL_FAULTS, "qemu", "the scenarios")?;
    caught_all(STACK_FAULTS, "stack", "the stack bound")?;
    caught_all(HOISTED_FAULTS, "hoisted", "the search for it")?;
    caught_all(
        CERTIFIED_FAULTS,
        "certified",
        "the comparison with what Ferrocene certifies",
    )?;
    caught_all(
        QUALIFIABLE_FAULTS,
        "qualifiable",
        "the build with the Rust of Ferrocene",
    )?;
    caught_all(
        CONSTRUCT_FAULTS,
        "constructs",
        "the check of the constructs",
    )?;
    caught_all(INJECTED_FAULTS, "inject", "the injected faults")
}

/// Seeds each of `faults` into a copy of the workspace, and fails unless
/// `cargo xtask <check>` on the board of each then fails.
fn caught_all(faults: &[(Fault, &str)], check: &str, by: &str) -> Result {
    let survived = each(faults, |worker, (fault, board)| {
        println!("{} ...", fault.about);
        let workspace = &copy(worker);
        let target = BOARDS.iter().find(|b| b.name == *board).map(|b| b.target);
        let target = target.ok_or_else(|| format!("unknown board {board}"))?;
        let original = seed(workspace, fault)?;
        // A fault that does not build is caught for the wrong reason.
        let build = [
            &["build", "--release"],
            DEVICE_CRATES,
            &["--target", target],
        ]
        .concat();
        let checked = || outcome(workspace, "cargo", &["xtask", check, board]);
        let result = outcome(workspace, "cargo", &build).and_then(|built| Ok((built, checked()?)));
        fs::write(workspace.join(fault.file), original)?;
        match result? {
            ((false, output), _) => {
                Err(format!("does not build: {}\n{output}", fault.about).into())
            }
            (_, (false, output)) if machine_failed(&output) => {
                Err(format!("not tried, the machine failed: {}\n{output}", fault.about).into())
            }
            (_, (survived, _)) => Ok(survived.then_some(fault.about)),
        }
    })?;
    let survivors: Vec<_> = survived.into_iter().flatten().collect();
    if survivors.is_empty() {
        println!("{by} caught all {} seeded faults", faults.len());
        Ok(())
    } else {
        Err(format!("not caught by {by}: {}", survivors.join("; ")).into())
    }
}

fn seeded_rust_faults() -> Result {
    let (not_mutated, jobs) = (NOT_MUTATED.join("|"), jobs().to_string());
    // The tool tests each fault in a copy of the code. Without being told,
    // it also copies what git leaves out: the libraries of the proofs,
    // several gigabytes for every job.
    let options = [
        "--gitignore",
        "true",
        "--jobs",
        &jobs,
        "--exclude-re",
        &not_mutated,
        "--output",
        "target/mutants",
        "--colors",
        "never",
    ];
    run(
        &root(),
        "cargo",
        &[&["mutants"], MIRI_TESTED, SAFE_TESTED, &options].concat(),
    )?;
    // The tool sets a fault that does not build aside, and one whose tests
    // fail counts as found, whatever made the build or the tests fail.
    for log in fs::read_dir(root().join("target/mutants/mutants.out/log"))? {
        let log = log?.path();
        if machine_failed(&String::from_utf8_lossy(&fs::read(&log)?)) {
            return Err(format!("not tried, the machine failed: {}", log.display()).into());
        }
    }
    Ok(())
}

/// What a tool prints when the machine fails it: no process or thread to
/// be had, no room on the disk, a compiler that gives up. A run that ends
/// so has shown nothing about the fault that was tried, and many things
/// at once are what makes a machine fail so.
const MACHINE_FAILED: &[&str] = &["(os error", "unexpectedly panicked"];

fn machine_failed(printed: &str) -> bool {
    MACHINE_FAILED.iter().any(|sign| printed.contains(sign))
}

/// Seeds `fault` below `dir` and returns the original content of its file.
fn seed(dir: &Path, fault: &Fault) -> Result<String> {
    let (content, seeded) = seeded(dir, fault)?;
    fs::write(dir.join(fault.file), seeded)?;
    Ok(content)
}

/// The content of the file of `fault` below `dir`, as it is and with the
/// fault.
fn seeded(dir: &Path, fault: &Fault) -> Result<(String, String)> {
    let content = fs::read_to_string(dir.join(fault.file))?;
    let seeded = match fault.original {
        "" => format!("{content}{}", fault.seeded),
        original if content.matches(original).count() == 1 => {
            content.replacen(original, fault.seeded, 1)
        }
        _ => {
            let Fault { about, file, .. } = fault;
            return Err(
                format!("{about}: the text to replace is not exactly once in {file}").into(),
            );
        }
    };
    Ok((content, seeded))
}

/// Every fault can still be seeded: the text that it replaces is in the
/// code exactly once. The faults quote the code, so a change to the code
/// can leave one behind, which `cargo xtask deep` would find only after
/// many minutes.
pub fn apply() -> Result {
    let proofs = root().join("proofs");
    let in_proofs = PROOF_FAULTS.iter().map(|(fault, _)| (&proofs, fault));
    let workspace = root();
    let in_shell = [
        SHELL_FAULTS,
        STACK_FAULTS,
        HOISTED_FAULTS,
        QUALIFIABLE_FAULTS,
        CERTIFIED_FAULTS,
        CONSTRUCT_FAULTS,
        INJECTED_FAULTS,
    ];
    let in_shell = in_shell.into_iter().flatten();
    let in_shell = in_shell.map(|(fault, _)| (&workspace, fault));
    let stale: Vec<_> = in_proofs
        .chain(in_shell)
        .filter_map(|(dir, fault)| seeded(dir, fault).err())
        .map(|error| error.to_string())
        .collect();
    if stale.is_empty() {
        Ok(())
    } else {
        Err(stale.join("\n").into())
    }
}

/// Makes `to` a copy of `from`, leaving out, and leaving alone, the entries
/// named in `except` at the top.
fn copy_tree(from: &Path, to: &Path, except: &[&str]) -> Result {
    fs::create_dir_all(to)?;
    let kept = |entry: &fs::DirEntry| !except.iter().any(|name| entry.file_name() == *name);
    for entry in fs::read_dir(to)? {
        let entry = entry?;
        if kept(&entry) {
            let path = entry.path();
            if path.is_dir() {
                fs::remove_dir_all(path)?
            } else {
                fs::remove_file(path)?
            }
        }
    }
    for entry in fs::read_dir(from)? {
        let entry = entry?;
        if kept(&entry) {
            copy_entry(&entry.path(), &to.join(entry.file_name()))?;
        }
    }
    Ok(())
}

fn copy_entry(from: &Path, to: &Path) -> Result {
    if from.is_dir() {
        fs::create_dir_all(to)?;
        for entry in fs::read_dir(from)? {
            let entry = entry?;
            copy_entry(&entry.path(), &to.join(entry.file_name()))?;
        }
    } else {
        // Written anew rather than copied with its old modification time:
        // Cargo would take what an earlier run built from a seeded fault
        // for up to date.
        fs::write(to, fs::read(from)?)?;
    }
    Ok(())
}

/// Runs a program quietly. Returns whether it succeeded, and what it
/// printed.
fn outcome(dir: &Path, program: &str, args: &[&str]) -> Result<(bool, String)> {
    // What runs in a copy does one thing at a time: the copies are what
    // runs at the same time.
    let output = Command::new(program)
        .args(args)
        .current_dir(dir)
        .env(JOBS, "1")
        .envs([git_limit()])
        .output()
        .map_err(|error| format!("cannot run {program}: {error}"))?;
    let printed = [output.stdout, output.stderr].concat();
    Ok((
        output.status.success(),
        String::from_utf8_lossy(&printed).into_owned(),
    ))
}
