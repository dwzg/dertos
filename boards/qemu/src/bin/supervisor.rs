//! Scenario: a supervisor, the faults of its tasks, a restart and the safe
//! state.
//!
//! `watch` is the supervisor of `flaky` and `steady`. `flaky` faults after
//! ten milliseconds, and the kernel notifies `watch`, which restarts it ten
//! milliseconds later: `flaky` starts anew, with its variables as they
//! were at its first start, and faults again at once. `watch` gives up and
//! stops; its own fault means the safe state, so the system stops there,
//! although `steady` could still run. A restart of `steady`, which has not
//! faulted, changes nothing, and a task that restarts a task that it is
//! not the supervisor of is stopped. A task that finds anything other than
//! it must shows up in the output a second later. The tasks are the
//! programs `supervisor-*` in `tasks/`.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call"
)]

dertos_board_qemu::scenario!("supervisor");
