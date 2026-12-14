//! How a first stage keeps its two words in flash, so that a loss of power
//! at any moment leaves either what it kept before or what it was keeping.
//!
//! Flash is written in records of four words, each into a place that has
//! been erased, and erased a page at a time. So the words are records,
//! written one after another into the first of two pages and then into the
//! second: each record holds the two words, a number, and the checksum of
//! the three (CRC-32C). Every record is written twice, into a pair of
//! places, and the second only when the first is complete. The pair with
//! the highest number that has a whole record counts. When a page has no
//! more room the other page is erased and the pair is the first in it;
//! until then the full page holds the newest pair.
//!
//! A record whose writing was cut off is not whole, or worse: its bits are
//! written by half, and it may read as whole at one start and not at the
//! next (ADR 0037). Nothing in the record shows that. The pair does: if its
//! second record is there, the first was complete. So a pair that is not
//! whole, or that something broken follows, is not relied on: what it keeps
//! is written again, after everything that was begun, before anybody acts
//! on it. The number grows by one for every pair of places, used or passed
//! over, so that it is higher than that of a record which shows itself
//! only later.
//!
//! A record that the flash does not take reads back otherwise than it was
//! written: it goes into the next pair that reads as erased. On a device a
//! record may also fail its reading, which the chip reports as a fault. The
//! program goes on with whatever was read, and the checksum decides.

use dertos_core::checksum;
use dertos_core::update::Kept;

/// A record as the flash holds it: four words.
pub type Record = [u32; 4];

/// What a record reads as where nothing has been written since the page
/// was erased.
pub const ERASED: Record = [u32::MAX; 4];

/// The two pages in which a first stage keeps its words.
pub trait Pages {
    /// How many records a page holds, an even number.
    fn slots(&self) -> usize;

    /// The record in `slot` of `page`, the first (0) or the second (1).
    fn read(&self, page: usize, slot: usize) -> Record;

    /// Writes `record` into `slot` of `page`, which reads as erased, and
    /// returns when the flash has done so.
    fn write(&mut self, page: usize, slot: usize, record: Record);

    /// Erases `page`.
    fn erase(&mut self, page: usize);
}

/// What the first stage keeps: that of the newest pair, or zero for both
/// words if there is none. If the writing of that pair or of one after it
/// may have been cut off, it is written again first.
// IMPLEMENTS: REQ-BOOT-006
pub fn kept(pages: &mut impl Pages) -> Kept {
    let newest = newest(pages);
    if !newest.complete {
        store(pages, &newest, newest.kept);
    }
    newest.kept
}

/// Keeps `kept` from now on, unless that is what is kept already. If the
/// flash takes it nowhere, what was kept before stays.
// IMPLEMENTS: REQ-BOOT-006
pub fn keep(pages: &mut impl Pages, kept: Kept) {
    let newest = newest(pages);
    if newest.kept.least != kept.least || newest.kept.trial != kept.trial {
        store(pages, &newest, kept);
    }
}

/// The newest pair.
struct Newest {
    kept: Kept,
    number: u32,
    page: usize,
    /// The pair of places after it, which may be past the end of the page.
    next: usize,
    /// Whether both its records are whole and nothing broken follows.
    complete: bool,
}

/// The pair with the highest number, or one before the first place if
/// there is none.
fn newest(pages: &impl Pages) -> Newest {
    let mut newest = Newest {
        kept: Kept { least: 0, trial: 0 },
        number: 0,
        page: 0,
        next: 0,
        complete: false,
    };
    for page in 0..2 {
        for pair in 0..pages.slots() / 2 {
            let [first, second] = places(pair).map(|slot| whole(pages.read(page, slot)));
            if let Some((kept, number)) = first.or(second)
                && number > newest.number
            {
                newest = Newest {
                    kept,
                    number,
                    page,
                    next: pair.saturating_add(1),
                    complete: first.is_some() && second.is_some(),
                };
            }
        }
    }
    let [slot, _] = places(newest.next);
    let after = if slot < pages.slots() {
        pages.read(newest.page, slot)
    } else {
        // The next pair goes there; until then an older one may be there.
        pages.read(newest.page ^ 1, 0)
    };
    let broken = after != ERASED && whole(after).is_none();
    Newest {
        complete: newest.complete && !broken,
        ..newest
    }
}

/// Writes a pair that keeps `kept` after the pair `newest`.
fn store(pages: &mut impl Pages, newest: &Newest, kept: Kept) {
    let mut number = newest.number;
    for pair in newest.next..pages.slots() / 2 {
        number = number.saturating_add(1);
        if write(pages, newest.page, pair, record(kept, number)) {
            return;
        }
    }
    let other = newest.page ^ 1;
    pages.erase(other);
    write(pages, other, 0, record(kept, number.saturating_add(1)));
}

/// Writes `record` into both places of `pair`, the second when the first
/// is complete. Returns whether both were erased and have taken it.
fn write(pages: &mut impl Pages, page: usize, pair: usize, record: Record) -> bool {
    for slot in places(pair) {
        if pages.read(page, slot) != ERASED {
            return false;
        }
        pages.write(page, slot, record);
        if pages.read(page, slot) != record {
            return false;
        }
    }
    true
}

/// The two places of `pair`.
fn places(pair: usize) -> [usize; 2] {
    let first = pair.saturating_mul(2);
    [first, first.saturating_add(1)]
}

/// What `record` keeps and its number, if it is whole.
fn whole([least, trial, number, sum]: Record) -> Option<(Kept, u32)> {
    (sum == check([least, trial, number])).then_some((Kept { least, trial }, number))
}

/// The record that keeps `kept` with the number `number`.
fn record(kept: Kept, number: u32) -> Record {
    [
        kept.least,
        kept.trial,
        number,
        check([kept.least, kept.trial, number]),
    ]
}

/// The checksum of three words, each with its least significant byte first.
fn check(words: [u32; 3]) -> u32 {
    let mut sum = checksum::NONE;
    for word in words {
        for byte in word.to_le_bytes() {
            sum = checksum::with(sum, byte);
        }
    }
    sum
}

#[cfg(test)]
#[allow(
    clippy::arithmetic_side_effects,
    reason = "Overflow checks are on, so an overflow here fails the test"
)]
mod tests {
    extern crate std;

    use super::*;
    use std::cell::Cell;
    use std::vec;
    use std::vec::Vec;

    /// What a place may hold.
    #[derive(Clone, Copy)]
    enum Place {
        /// The same at every reading.
        Firm(Record),
        /// Where a write or an erase was cut off: one or the other, at
        /// every reading anew.
        Torn(Record, Record),
    }

    /// What a write or an erase that is cut off may leave, when the place
    /// held the first and was to hold the second.
    const CUT: [fn(Record, Record) -> Place; 6] = [
        |before, _| Place::Firm(before),
        |_, after| Place::Firm(after),
        |_, after| Place::Firm([after[0], after[1], u32::MAX, u32::MAX]),
        |_, after| Place::Torn([0x1234_5678; 4], after),
        |_, after| Place::Torn([after[0], after[1], after[2], 0x5A5A_5A5A], after),
        |before, _| Place::Torn([0x1234_5678; 4], before),
    ];

    /// Pages in memory that count the writes and erases made on them, and
    /// cut off the one numbered `cut`, as a loss of power would, in the
    /// way that `how` says. Nothing is written after that.
    #[derive(Clone)]
    struct Flash {
        places: [Vec<Place>; 2],
        done: usize,
        cut: Option<usize>,
        how: usize,
        /// Which way the torn places read: a bit for each reading, the
        /// lowest first, over and over.
        sight: Cell<u8>,
        /// The pages whose places read as erased and cannot be written
        /// until the page is erased, as the device leaves them that its
        /// debug probe has written with what erased flash reads as.
        stuck: [bool; 2],
    }

    impl Flash {
        fn new(slots: usize, fill: Record) -> Self {
            Self {
                places: [
                    vec![Place::Firm(fill); slots],
                    vec![Place::Firm(fill); slots],
                ],
                done: 0,
                cut: None,
                how: 0,
                sight: Cell::new(0),
                stuck: [false; 2],
            }
        }

        /// The power fails in the `after`-th operation from now, in the
        /// way `how`.
        fn fail(&mut self, after: usize, how: usize) {
            self.cut = Some(self.done + after);
            self.how = how;
        }

        /// Whether the power has failed.
        fn off(&self) -> bool {
            self.cut.is_some_and(|cut| self.done > cut)
        }

        /// What becomes of a place in the next operation, whose number is
        /// `at`: nothing once the power is gone.
        fn becomes(&self, at: usize, before: Place, after: Record) -> Place {
            match self.cut {
                Some(cut) if at > cut => before,
                Some(cut) if at == cut => match before {
                    Place::Firm(before) => CUT[self.how](before, after),
                    torn @ Place::Torn(..) => torn,
                },
                _ => Place::Firm(after),
            }
        }
    }

    impl Pages for Flash {
        fn slots(&self) -> usize {
            self.places[0].len()
        }

        fn read(&self, page: usize, slot: usize) -> Record {
            match self.places[page][slot] {
                Place::Firm(record) => record,
                Place::Torn(one, other) => {
                    let sight = self.sight.get();
                    self.sight.set(sight.rotate_right(1));
                    if sight & 1 == 0 { one } else { other }
                }
            }
        }

        fn write(&mut self, page: usize, slot: usize, record: Record) {
            let at = self.done;
            self.done += 1;
            let before = self.places[page][slot];
            if let Place::Firm(before) = before
                && !self.off()
            {
                assert_eq!(before, ERASED, "written over");
            }
            // A torn place may read as erased, and takes nothing.
            if !self.stuck[page] && matches!(before, Place::Firm(_)) {
                self.places[page][slot] = self.becomes(at, before, record);
            }
        }

        fn erase(&mut self, page: usize) {
            let at = self.done;
            self.done += 1;
            for slot in 0..self.slots() {
                // Cut off, it has erased every other place.
                let before = self.places[page][slot];
                self.places[page][slot] = if self.cut == Some(at) && slot % 2 == self.how % 2 {
                    Place::Firm(ERASED)
                } else {
                    self.becomes(at, before, ERASED)
                };
            }
            if !self.off() {
                self.stuck[page] = false;
            }
        }
    }

    /// The `n`-th of a series of values, each different from the one
    /// before.
    fn value(n: u32) -> Kept {
        Kept {
            least: n / 2,
            trial: n % 3,
        }
    }

    fn same(a: Kept, b: Kept) -> bool {
        a.least == b.least && a.trial == b.trial
    }

    /// The states of a device before its first start.
    fn new(slots: usize) -> [Flash; 3] {
        let mut stuck = Flash::new(slots, ERASED);
        stuck.stuck = [true; 2];
        [Flash::new(slots, ERASED), Flash::new(slots, [0; 4]), stuck]
    }

    // TESTS: REQ-BOOT-006
    #[test]
    fn what_is_kept_is_read_back() {
        for mut flash in new(6) {
            assert!(same(kept(&mut flash), value(0)));
            // Seven pages full, and so both pages erased several times.
            for n in 1..=21 {
                keep(&mut flash, value(n));
                assert!(same(kept(&mut flash), value(n)), "{n}");
            }
        }
    }

    // TESTS: REQ-BOOT-006
    #[test]
    fn a_start_that_changes_nothing_writes_nothing() {
        let mut flash = Flash::new(6, ERASED);
        kept(&mut flash);
        // On a new device the first start writes a pair.
        assert_eq!(flash.done, 2);
        // Seven pairs: two pages full, with one erased, and one pair more.
        for n in 1..=7 {
            keep(&mut flash, value(n));
            let done = flash.done;
            assert!(same(kept(&mut flash), value(n)));
            keep(&mut flash, value(n));
            assert_eq!(flash.done, done, "{n}");
        }
    }

    // TESTS: REQ-BOOT-006
    #[test]
    fn a_record_that_the_flash_does_not_take_goes_elsewhere() {
        let mut flash = Flash::new(6, ERASED);
        flash.stuck = [true, true];
        keep(&mut flash, value(1));
        assert!(same(kept(&mut flash), value(1)));
        // Neither page took a record until it was erased.
        assert_eq!(flash.stuck, [true, false]);
    }

    // TESTS: REQ-BOOT-006
    #[test]
    fn a_changed_record_is_made_up_for_by_the_other_of_its_pair() {
        for slot in 2..4 {
            for word in 0..4 {
                let mut flash = Flash::new(6, ERASED);
                keep(&mut flash, value(1));
                keep(&mut flash, value(2));
                let mut changed = flash.read(0, slot);
                changed[word] ^= 1 << 7;
                flash.places[0][slot] = Place::Firm(changed);
                let done = flash.done;
                assert!(same(kept(&mut flash), value(2)), "{slot} {word}");
                // And there are two again.
                assert_eq!(flash.done, done + 2);
                kept(&mut flash);
                assert_eq!(flash.done, done + 2);
            }
        }
    }

    // TESTS: REQ-BOOT-006
    #[test]
    fn erased_flash_holds_no_record() {
        assert!(whole(ERASED).is_none());
    }

    /// Whatever write or erase the power fails in, whatever that leaves,
    /// and however that reads from then on, also if the power fails again
    /// in the next start: the first start that goes through reads what was
    /// kept before or what was being kept, every later one reads the same,
    /// and keeping goes on from there.
    // TESTS: REQ-BOOT-006
    #[test]
    fn a_loss_of_power_leaves_the_old_words_or_the_new() {
        const SLOTS: usize = 4;
        const VALUES: u32 = 6;
        const SIGHTS: [u8; 6] = [0, 0xFF, 0b0101_0101, 0b1010_1010, 0b0011_0110, 0b1101_0010];
        for device in new(SLOTS) {
            let mut uncut = device.clone();
            for n in 1..=VALUES {
                keep(&mut uncut, value(n));
            }
            for cut in 0..uncut.done {
                for how in 0..CUT.len() {
                    let mut flash = device.clone();
                    flash.fail(cut, how);
                    let mut n = 0;
                    while !flash.off() {
                        n += 1;
                        keep(&mut flash, value(n));
                    }
                    for sight in SIGHTS {
                        // A start writes three times at most.
                        for again in 0..4 {
                            for how in 0..CUT.len() {
                                let mut flash = flash.clone();
                                flash.sight.set(sight);
                                flash.fail(again, how);
                                kept(&mut flash);
                                flash.cut = None;
                                recovers(flash, n);
                            }
                        }
                    }
                }
            }
        }
    }

    /// The power is back after it has failed while value `n` was written.
    fn recovers(mut flash: Flash, n: u32) {
        let read = kept(&mut flash);
        assert!(same(read, value(n - 1)) || same(read, value(n)), "{n}");
        for sight in [0, 0xFF, 0b0101_0101, 0b0010_1101] {
            flash.sight.set(sight);
            assert!(same(kept(&mut flash), read), "{n}, read again");
        }
        for m in n + 1..=n + 5 {
            keep(&mut flash, value(m));
            for sight in [0, 0xFF] {
                flash.sight.set(sight);
                assert!(same(kept(&mut flash), value(m)), "{n}, then {m}");
            }
        }
    }
}
