//! Scenario: notifications between tasks.
//!
//! Two tasks notify a collector, which gets a notification at once while
//! it waits for a message, and otherwise all that have come when it next
//! asks for one, before any message. Nobody waits for the collector to
//! take a notification, and none wakes it from its sleep. A task that sets
//! a notification beyond those that it may set, and one that may set
//! none, are stopped, and the collector sees nothing of either. A task
//! that finds anything other than it must shows up in the output a second
//! later. The tasks are the programs `notify-*` in `tasks/`.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call"
)]

dertos_board_qemu::scenario!("notify");
