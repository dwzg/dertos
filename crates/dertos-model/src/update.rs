//! The model of the decision which of two systems starts, and the
//! comparison of the core with it.
//!
//! The core follows the two places one after the other. The model asks
//! where a version is, and takes the newest of what may start with a
//! maximum. A mistake in one statement is unlikely to be made in the other
//! as well.

use dertos_core::update::{Kept, Said, Slot, start};

/// What a first stage keeps after a start and the place whose system it
/// starts, 0 or 1: the oldest version that may start, the version on
/// trial, and the place. `systems` are the versions of the systems in the
/// two places.
pub fn decide(kept: Kept, said: Said, systems: [Option<u32>; 2]) -> (u32, u32, Option<usize>) {
    let place_of = |version: u32| systems.iter().position(|found| *found == Some(version));
    // A trial that went well: nothing older starts again.
    let went_well = kept.trial > kept.least && said.good == kept.trial;
    let least = match place_of(kept.trial) {
        Some(_) if went_well => kept.trial,
        _ => kept.least,
    };
    // A newer system that is asked for is tried.
    if let Some(place) = place_of(said.wanted).filter(|_| said.wanted > least) {
        return (least, said.wanted, Some(place));
    }
    // Otherwise the system that was settled on, and without it the newest
    // that may start.
    let newest = systems.iter().flatten().filter(|found| **found >= least);
    match place_of(least) {
        Some(place) => (least, 0, Some(place)),
        None => match newest.max() {
            Some(version) => (*version, 0, place_of(*version)),
            None => (least, 0, None),
        },
    }
}

/// Whether the core and the model decide the same.
pub fn agree(kept: Kept, said: Said, first: Option<u32>, second: Option<u32>) -> bool {
    let decided = start(kept, said, first, second);
    let place = decided.slot.map(|slot| match slot {
        Slot::First => 0,
        Slot::Second => 1,
    });
    (decided.kept.least, decided.kept.trial, place) == decide(kept, said, [first, second])
}

/// Compares the core with the model for every choice of the six values
/// from a few versions that lie next to each other, and the greatest.
/// Returns the number of cases.
///
/// # Errors
///
/// The name of the function of the core that disagrees with the model.
pub fn check() -> Result<u32, &'static str> {
    const VERSIONS: [u32; 5] = [0, 1, 2, 3, u32::MAX];
    const SYSTEMS: [Option<u32>; 6] = [None, Some(0), Some(1), Some(2), Some(3), Some(u32::MAX)];
    let mut cases = 0_u32;
    for least in VERSIONS {
        for trial in VERSIONS {
            for wanted in VERSIONS {
                for good in VERSIONS {
                    for first in SYSTEMS {
                        for second in SYSTEMS {
                            let (kept, said) = (Kept { least, trial }, Said { wanted, good });
                            if !agree(kept, said, first, second) {
                                return Err("update::start");
                            }
                            cases = cases.saturating_add(1);
                        }
                    }
                }
            }
        }
    }
    Ok(cases)
}

#[cfg(test)]
mod tests {
    use super::*;

    // TESTS: REQ-UPD-001
    // TESTS: REQ-UPD-002
    // TESTS: REQ-UPD-003
    // TESTS: REQ-UPD-004
    #[test]
    fn core_agrees_with_model_on_every_small_case() {
        assert_eq!(check(), Ok(22_500));
    }

    // TESTS: REQ-UPD-004
    #[test]
    fn the_model_tries_settles_and_goes_back() {
        let nothing = Said { wanted: 0, good: 0 };
        let systems = [Some(4), Some(5)];
        let asked = Said { wanted: 5, good: 0 };
        let kept = |least, trial| Kept { least, trial };
        assert_eq!(decide(kept(4, 0), nothing, systems), (4, 0, Some(0)));
        assert_eq!(decide(kept(4, 0), asked, systems), (4, 5, Some(1)));
        assert_eq!(decide(kept(4, 5), nothing, systems), (4, 0, Some(0)));
        let good = Said { wanted: 0, good: 5 };
        assert_eq!(decide(kept(4, 5), good, systems), (5, 0, Some(1)));
        assert_eq!(decide(kept(5, 0), nothing, [Some(4), None]), (5, 0, None));
        assert_eq!(
            decide(kept(0, 0), nothing, [None, Some(7)]),
            (7, 0, Some(1))
        );
    }
}

#[cfg(kani)]
mod proofs {
    use super::*;

    /// The core and the model decide the same, whatever is kept, said and
    /// in the two places.
    // MODEL-CHECKS: REQ-UPD-001
    // MODEL-CHECKS: REQ-UPD-002
    // MODEL-CHECKS: REQ-UPD-003
    // MODEL-CHECKS: REQ-UPD-004
    #[kani::proof]
    #[kani::unwind(3)]
    fn start_agrees_with_model() {
        let kept = Kept {
            least: kani::any(),
            trial: kani::any(),
        };
        let said = Said {
            wanted: kani::any(),
            good: kani::any(),
        };
        assert!(agree(kept, said, kani::any(), kani::any()));
    }
}
