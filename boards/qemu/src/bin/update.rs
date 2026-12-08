//! Scenario: a device is updated, and no old system comes back.
//!
//! This is the old release, version 1, in the first of the two places for
//! a system. A newer one has been received: `cargo xtask` puts the images
//! of the system `updated`, version 2, into the second place, and the list
//! of them with its signature where the task of this system finds it. The
//! task installs the list and asks the first stage to try the new system.
//! The machine is reset whenever a system ends with something for the
//! first stage to do, so one run is a row of starts:
//!
//! 1. Version 1 starts, as the only system there. It installs and asks.
//! 2. Version 2 starts on trial, and says nothing.
//! 3. So version 1 starts again. It asks again.
//! 4. Version 2 starts on trial, and says that it runs well.
//! 5. Version 2 starts, settled on. It asks for version 1, as a system
//!    that was taken over might.
//! 6. Version 2 starts all the same, and the run ends.
//!
//! The tasks are the programs `update-installer` and `updated-judge` in
//! `tasks/`.

#![no_std]
#![no_main]
#![allow(
    unsafe_code,
    reason = "The entry points that the reset code and the trap handler call"
)]

dertos_board_qemu::scenario!("update");
