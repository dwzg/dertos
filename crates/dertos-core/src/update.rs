//! Which of two systems a first stage starts.
//!
//! A device has room for two systems, so that a new one can be written
//! while the old one runs and stays as it is. Every system has a version,
//! which is part of what is signed. The first stage keeps two numbers from
//! one start to the next ([`Kept`]): the oldest version that may start,
//! and the version that it has started on trial. The system that ran can
//! leave it two more ([`Said`]): a version that it wants tried, and a
//! version that it found to run well.
//!
//! [`start`] is the decision. A new system is started once, on trial, when
//! the running one asks for it. If it says that it runs well, nothing
//! older starts again. If it does not, the system before it starts at the
//! next start, as if nothing had been tried. The oldest version that may
//! start never falls, and while one of the two systems may start, one is
//! started: whenever the power fails, the next start finds a system.

/// What a first stage keeps from one start to the next.
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq))]
pub struct Kept {
    /// The oldest version that may start.
    pub least: u32,
    /// The version that was started on trial and has not yet been found
    /// to run well, or zero.
    pub trial: u32,
}

/// What the system that ran leaves for the first stage. Zero says
/// nothing.
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq))]
pub struct Said {
    /// The version that the first stage is asked to try.
    pub wanted: u32,
    /// The version that runs well.
    pub good: u32,
}

/// One of the two places for a system.
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq))]
pub enum Slot {
    /// The place that follows the first stage.
    First,
    /// The other place.
    Second,
}

/// What a first stage does at a start: what it keeps from now on, and the
/// system that it starts, if any.
#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq))]
pub struct Start {
    /// What the first stage keeps, in place of what it kept.
    pub kept: Kept,
    /// The place of the system that starts. `None`: no system starts.
    pub slot: Option<Slot>,
}

/// Whether the system in a place is of version `version`.
fn holds(system: Option<u32>, version: u32) -> bool {
    match system {
        Some(found) => found == version,
        None => false,
    }
}

/// Whether the system in a place may start: it is there and not older
/// than `least`.
fn may(system: Option<u32>, least: u32) -> bool {
    match system {
        Some(version) => version >= least,
        None => false,
    }
}

/// The system in a place if it may start.
fn allowed(system: Option<u32>, least: u32) -> Option<u32> {
    if may(system, least) { system } else { None }
}

/// Whether the trial went well: a system was on trial, the system that
/// ran says that this version runs well, and it is still there.
fn went_well(kept: Kept, said: Said, first: Option<u32>, second: Option<u32>) -> bool {
    kept.trial > kept.least
        && said.good == kept.trial
        && (holds(first, kept.trial) || holds(second, kept.trial))
}

/// Whether the system in a place is to be tried: the system that ran
/// wants its version tried, and it is newer than `least`.
fn asked(system: Option<u32>, said: Said, least: u32) -> bool {
    said.wanted > least && holds(system, said.wanted)
}

/// The system in `slot` starts, and is the one that later starts are
/// measured by: nothing older than its version `least` starts again.
fn settled(least: u32, slot: Slot) -> Start {
    Start {
        kept: Kept { least, trial: 0 },
        slot: Some(slot),
    }
}

/// The newer of the systems that may start is started and settled on. No
/// system starts if there is none.
fn newest(first: Option<u32>, second: Option<u32>, least: u32) -> Start {
    match first {
        Some(one) => match second {
            Some(other) => {
                if other > one {
                    settled(other, Slot::Second)
                } else {
                    settled(one, Slot::First)
                }
            }
            None => settled(one, Slot::First),
        },
        None => match second {
            Some(other) => settled(other, Slot::Second),
            None => Start {
                kept: Kept { least, trial: 0 },
                slot: None,
            },
        },
    }
}

/// What a first stage does at a start. `first` and `second` are the
/// versions of the systems in the two places, of each that is signed and
/// whose every image is the one listed, and `None` for a place without
/// such a system.
///
/// In this order:
///
/// 1. A trial is over. If the system on trial has said that it runs well
///    and is still there, nothing older than it may start from now on.
/// 2. If the system that ran wants a version tried that is newer than
///    what may start at the least, and a system of that version is there,
///    it starts on trial.
/// 3. Otherwise the system of the oldest version that may start starts:
///    the one that was settled on last.
/// 4. If that is not there, because the device is new or the system is
///    gone, the newer of the systems that may start starts and is settled
///    on.
// IMPLEMENTS: REQ-UPD-001
// IMPLEMENTS: REQ-UPD-002
// IMPLEMENTS: REQ-UPD-003
// IMPLEMENTS: REQ-UPD-004
// IMPLEMENTS: REQ-KRN-001
pub fn start(kept: Kept, said: Said, first: Option<u32>, second: Option<u32>) -> Start {
    let least = if went_well(kept, said, first, second) {
        kept.trial
    } else {
        kept.least
    };
    let first = allowed(first, least);
    let second = allowed(second, least);
    let trial = Kept {
        least,
        trial: said.wanted,
    };
    if asked(first, said, least) {
        Start {
            kept: trial,
            slot: Some(Slot::First),
        }
    } else if asked(second, said, least) {
        Start {
            kept: trial,
            slot: Some(Slot::Second),
        }
    } else if holds(first, least) {
        settled(least, Slot::First)
    } else if holds(second, least) {
        settled(least, Slot::Second)
    } else {
        newest(first, second, least)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const NOTHING: Said = Said { wanted: 0, good: 0 };

    fn kept(least: u32, trial: u32) -> Kept {
        Kept { least, trial }
    }

    fn starts(kept: Kept, slot: Slot) -> Start {
        Start {
            kept,
            slot: Some(slot),
        }
    }

    // TESTS: REQ-UPD-003
    #[test]
    fn a_new_device_settles_on_the_system_that_it_has() {
        let start = start(kept(0, 0), NOTHING, Some(4), None);
        assert_eq!(start, starts(kept(4, 0), Slot::First));
        let start = super::start(kept(0, 0), NOTHING, None, Some(4));
        assert_eq!(start, starts(kept(4, 0), Slot::Second));
    }

    // TESTS: REQ-UPD-003
    #[test]
    fn the_system_that_was_settled_on_starts_whatever_else_is_there() {
        for other in [None, Some(1), Some(4), Some(9)] {
            let start = start(kept(4, 0), NOTHING, Some(4), other);
            assert_eq!(start, starts(kept(4, 0), Slot::First), "{other:?}");
        }
        for other in [None, Some(1), Some(9)] {
            let start = start(kept(4, 0), NOTHING, other, Some(4));
            assert_eq!(start, starts(kept(4, 0), Slot::Second), "{other:?}");
        }
    }

    // TESTS: REQ-UPD-004
    #[test]
    fn a_newer_system_that_is_asked_for_starts_on_trial() {
        let asked = Said { wanted: 5, good: 0 };
        let start = start(kept(4, 0), asked, Some(4), Some(5));
        assert_eq!(start, starts(kept(4, 5), Slot::Second));
        let start = super::start(kept(4, 0), asked, Some(5), Some(4));
        assert_eq!(start, starts(kept(4, 5), Slot::First));
    }

    // TESTS: REQ-UPD-004
    #[test]
    fn nothing_is_tried_that_is_not_asked_for_not_newer_or_not_there() {
        let settled = starts(kept(4, 0), Slot::First);
        // Not asked for.
        assert_eq!(start(kept(4, 0), NOTHING, Some(4), Some(5)), settled);
        // Not the version that is there.
        let asked = Said { wanted: 6, good: 0 };
        assert_eq!(start(kept(4, 0), asked, Some(4), Some(5)), settled);
        // Not newer: the same, and older.
        let asked = Said { wanted: 4, good: 0 };
        assert_eq!(start(kept(4, 0), asked, Some(4), Some(4)), settled);
        let asked = Said { wanted: 3, good: 0 };
        assert_eq!(start(kept(4, 0), asked, Some(4), Some(3)), settled);
    }

    // TESTS: REQ-UPD-002
    // TESTS: REQ-UPD-004
    #[test]
    fn a_trial_that_went_well_is_settled_on_and_the_older_system_starts_no_more() {
        let good = Said { wanted: 0, good: 5 };
        let start = start(kept(4, 5), good, Some(4), Some(5));
        assert_eq!(start, starts(kept(5, 0), Slot::Second));
        // From now on, even if the new system is gone.
        let start = super::start(start.kept, NOTHING, Some(4), None);
        assert_eq!(start.slot, None);
        assert_eq!(start.kept, kept(5, 0));
    }

    // TESTS: REQ-UPD-004
    #[test]
    fn a_trial_that_is_not_said_to_have_gone_well_ends_with_the_system_before() {
        let back = starts(kept(4, 0), Slot::First);
        assert_eq!(start(kept(4, 5), NOTHING, Some(4), Some(5)), back);
        // Another version said to be good is not this trial.
        let other = Said { wanted: 0, good: 6 };
        assert_eq!(start(kept(4, 5), other, Some(4), Some(5)), back);
        // The system on trial is gone.
        let good = Said { wanted: 0, good: 5 };
        assert_eq!(start(kept(4, 5), good, Some(4), None), back);
        assert_eq!(start(kept(4, 5), good, Some(4), Some(6)), back);
    }

    // TESTS: REQ-UPD-004
    #[test]
    fn a_system_is_good_only_if_it_was_on_trial() {
        // No trial, and a system that says of a newer one that it is good.
        let good = Said { wanted: 0, good: 5 };
        let start = start(kept(4, 0), good, Some(4), Some(5));
        assert_eq!(start, starts(kept(4, 0), Slot::First));
        // What is kept makes no sense: a trial of what may start anyway.
        let good = Said { wanted: 0, good: 3 };
        let start = super::start(kept(4, 3), good, Some(4), Some(3));
        assert_eq!(start, starts(kept(4, 0), Slot::First));
    }

    // TESTS: REQ-UPD-004
    #[test]
    fn a_trial_can_be_asked_for_again_and_end_at_the_start_of_the_next() {
        // The trial of 5 went well, and 6 is asked for at the same start.
        let both = Said { wanted: 6, good: 5 };
        let start = start(kept(4, 5), both, Some(6), Some(5));
        assert_eq!(start, starts(kept(5, 6), Slot::First));
        // The trial of 5 did not, and is asked for again.
        let again = Said { wanted: 5, good: 0 };
        let start = super::start(kept(4, 5), again, Some(4), Some(5));
        assert_eq!(start, starts(kept(4, 5), Slot::Second));
    }

    // TESTS: REQ-UPD-001
    // TESTS: REQ-UPD-002
    #[test]
    fn a_system_older_than_what_may_start_does_not_start() {
        let start = start(kept(4, 0), NOTHING, Some(3), None);
        assert_eq!(start.slot, None);
        assert_eq!(start.kept, kept(4, 0));
        let asked = Said { wanted: 3, good: 3 };
        let start = super::start(kept(4, 3), asked, Some(3), Some(2));
        assert_eq!(start.slot, None);
        assert_eq!(start.kept, kept(4, 0));
    }

    // TESTS: REQ-UPD-003
    #[test]
    fn when_the_settled_system_is_gone_the_newer_of_what_may_start_is_settled_on() {
        let start = start(kept(4, 0), NOTHING, Some(6), Some(7));
        assert_eq!(start, starts(kept(7, 0), Slot::Second));
        let start = super::start(kept(4, 0), NOTHING, Some(7), Some(6));
        assert_eq!(start, starts(kept(7, 0), Slot::First));
        let start = super::start(kept(4, 0), NOTHING, Some(6), Some(6));
        assert_eq!(start, starts(kept(6, 0), Slot::First));
        let start = super::start(kept(4, 0), NOTHING, Some(3), Some(6));
        assert_eq!(start, starts(kept(6, 0), Slot::Second));
        let start = super::start(kept(4, 0), NOTHING, None, None);
        assert_eq!(start.slot, None);
    }

    // TESTS: REQ-UPD-001
    // TESTS: REQ-UPD-002
    // TESTS: REQ-UPD-003
    #[test]
    fn whatever_is_kept_said_and_there_a_start_keeps_its_promises() {
        let versions = [0, 1, 2, 3, u32::MAX];
        let systems = [None, Some(0), Some(1), Some(2), Some(3), Some(u32::MAX)];
        for least in versions {
            for trial in versions {
                for wanted in versions {
                    for good in versions {
                        for first in systems {
                            for second in systems {
                                let before = kept(least, trial);
                                let start = start(before, Said { wanted, good }, first, second);
                                let case = (before, wanted, good, first, second);
                                // Nothing older than before may start.
                                assert!(start.kept.least >= least, "{case:?}");
                                // What starts is there and may start.
                                let started = match start.slot {
                                    Some(Slot::First) => first,
                                    Some(Slot::Second) => second,
                                    None => None,
                                };
                                if start.slot.is_some() {
                                    let version = started.expect("what starts is there");
                                    assert!(version >= start.kept.least, "{case:?}");
                                }
                                // While a system may start, one starts.
                                let may = |system: Option<u32>| system.is_some_and(|v| v >= least);
                                if may(first) || may(second) {
                                    assert!(start.slot.is_some(), "{case:?}");
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}
