//! How a first stage keeps its two words in flash, so that a loss of power
//! at any moment leaves either what it kept before or what it was keeping.
//!
//! Flash is written in records of four words, each into a place that has
//! been erased, and erased a page at a time. So the words are records,
//! written one after another into the first of two pages and then into the
//! second: each record holds the two words, a number one higher than that
//! of the record before, and the checksum of the three (CRC-32C). The
//! newest record that is whole counts. A record whose writing was cut off
//! is not whole: it is passed over, and the next one goes after it. So is
//! one that the flash does not take, which reads back otherwise than it was
//! written: the record goes into the next place that reads as erased. When
//! a page has no more room the other page is erased and the record is the
//! first in it; until then the full page holds the newest record.
//!
//! On a device a record whose writing was cut off may also fail its
//! reading, which the chip reports as a fault. The program goes on with
//! whatever was read, and the checksum decides (ADR 0037).

use dertos_core::checksum;
use dertos_core::update::Kept;

/// A record as the flash holds it: four words.
pub type Record = [u32; 4];

/// What a record reads as where nothing has been written since the page
/// was erased.
pub const ERASED: Record = [u32::MAX; 4];

/// The two pages in which a first stage keeps its words.
pub trait Pages {
    /// How many records a page holds.
    fn slots(&self) -> usize;

    /// The record in `slot` of `page`, the first (0) or the second (1).
    fn read(&self, page: usize, slot: usize) -> Record;

    /// Writes `record` into `slot` of `page`, which reads as erased.
    fn write(&mut self, page: usize, slot: usize, record: Record);

    /// Erases `page`.
    fn erase(&mut self, page: usize);
}

/// What the first stage keeps: that of the newest whole record, or zero for
/// both words if there is none.
// IMPLEMENTS: REQ-BOOT-006
pub fn kept(pages: &impl Pages) -> Kept {
    newest(pages).map_or(Kept { least: 0, trial: 0 }, |newest| newest.kept)
}

/// Keeps `kept` from now on: writes a record after the newest, unless that
/// already keeps the same. If the flash takes it nowhere, what was kept
/// before stays.
// IMPLEMENTS: REQ-BOOT-006
pub fn keep(pages: &mut impl Pages, kept: Kept) {
    let newest = newest(pages);
    let now = newest.map_or(Kept { least: 0, trial: 0 }, |newest| newest.kept);
    if now.least == kept.least && now.trial == kept.trial {
        return;
    }
    let (page, after, number) = newest.map_or((0, 0, 1), |newest| {
        let next = newest.slot.saturating_add(1);
        (newest.page, next, newest.number.wrapping_add(1))
    });
    let record = record(kept, number);
    for slot in after..pages.slots() {
        if pages.read(page, slot) == ERASED {
            pages.write(page, slot, record);
            if pages.read(page, slot) == record {
                return;
            }
        }
    }
    let other = page ^ 1;
    pages.erase(other);
    pages.write(other, 0, record);
}

/// A whole record: where it is, what it keeps and its number.
#[derive(Clone, Copy)]
struct Found {
    page: usize,
    slot: usize,
    kept: Kept,
    number: u32,
}

/// The whole record with the highest number.
fn newest(pages: &impl Pages) -> Option<Found> {
    let mut newest: Option<Found> = None;
    for page in 0..2 {
        for slot in 0..pages.slots() {
            let [least, trial, number, sum] = pages.read(page, slot);
            let whole = sum == check([least, trial, number]);
            if whole && newest.is_none_or(|newest| number > newest.number) {
                let kept = Kept { least, trial };
                newest = Some(Found {
                    page,
                    slot,
                    kept,
                    number,
                });
            }
        }
    }
    newest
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
    use std::vec;
    use std::vec::Vec;

    /// What may be left where a write or an erase was cut off: a record of
    /// which some words are written, or what reads as nothing at all.
    const CUT: [fn(Record, Record) -> Record; 4] = [
        |before, _| before,
        |_, after| [after[0], after[1], u32::MAX, u32::MAX],
        |_, after| [after[0], after[1], after[2], 0x5A5A_5A5A],
        |_, _| [0x1234_5678; 4],
    ];

    /// Pages in memory that count the writes and erases made on them, and
    /// cut off the one numbered `cut`, as a loss of power would, in the
    /// way that `how` says. Nothing is written after that.
    struct Flash {
        records: [Vec<Record>; 2],
        done: usize,
        cut: Option<(usize, usize)>,
        /// The pages whose records read as erased and cannot be written
        /// until the page is erased, as the device leaves them that its
        /// debug probe has written with what erased flash reads as.
        stuck: [bool; 2],
    }

    impl Flash {
        fn new(slots: usize, fill: Record) -> Self {
            Self {
                records: [vec![fill; slots], vec![fill; slots]],
                done: 0,
                cut: None,
                stuck: [false; 2],
            }
        }

        /// Whether the next operation goes through; `None` if it is the one
        /// that is cut off, with what it leaves, and `Some(false)` if the
        /// power is gone already.
        fn next(&mut self) -> Option<bool> {
            let at = self.done;
            self.done += 1;
            match self.cut {
                Some((cut, _)) if at == cut => None,
                Some((cut, _)) if at > cut => Some(false),
                _ => Some(true),
            }
        }

        fn how(&self) -> usize {
            self.cut.map_or(0, |(_, how)| how)
        }
    }

    impl Pages for Flash {
        fn slots(&self) -> usize {
            self.records[0].len()
        }

        fn read(&self, page: usize, slot: usize) -> Record {
            self.records[page][slot]
        }

        fn write(&mut self, page: usize, slot: usize, record: Record) {
            let how = self.how();
            match self.next() {
                Some(true) => {
                    assert_eq!(self.records[page][slot], ERASED, "written over");
                    if !self.stuck[page] {
                        self.records[page][slot] = record;
                    }
                }
                Some(false) => {}
                None => self.records[page][slot] = CUT[how](ERASED, record),
            }
        }

        fn erase(&mut self, page: usize) {
            let how = self.how();
            match self.next() {
                Some(true) => {
                    self.records[page].fill(ERASED);
                    self.stuck[page] = false;
                }
                Some(false) => {}
                // Erasing cut off leaves some records as they were, and the
                // others erased or not readable.
                None => {
                    for (slot, record) in self.records[page].iter_mut().enumerate() {
                        if slot % 2 == how % 2 {
                            *record = CUT[how](*record, ERASED);
                        }
                    }
                }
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

    // TESTS: REQ-BOOT-006
    #[test]
    fn what_is_kept_is_read_back() {
        for fill in [ERASED, [0; 4]] {
            let mut flash = Flash::new(3, fill);
            assert!(same(kept(&flash), value(0)));
            // Seven pages full, and so both pages erased several times.
            for n in 1..=21 {
                keep(&mut flash, value(n));
                assert!(same(kept(&flash), value(n)), "{n}");
            }
        }
    }

    // TESTS: REQ-BOOT-006
    #[test]
    fn keeping_what_is_kept_writes_nothing() {
        let mut flash = Flash::new(3, ERASED);
        keep(&mut flash, value(0));
        assert_eq!(flash.done, 0);
        keep(&mut flash, value(1));
        keep(&mut flash, value(1));
        assert_eq!(flash.done, 1);
    }

    // TESTS: REQ-BOOT-006
    #[test]
    fn a_record_that_the_flash_does_not_take_goes_elsewhere() {
        let mut flash = Flash::new(3, ERASED);
        flash.stuck = [true, true];
        keep(&mut flash, value(1));
        assert!(same(kept(&flash), value(1)));
        keep(&mut flash, value(2));
        assert!(same(kept(&flash), value(2)));
        // Neither page took a record until it was erased.
        assert_eq!(flash.stuck, [true, false]);
    }

    // TESTS: REQ-BOOT-006
    #[test]
    fn a_record_with_a_bit_changed_is_not_whole() {
        let mut flash = Flash::new(3, ERASED);
        keep(&mut flash, value(1));
        keep(&mut flash, value(2));
        for word in 0..4 {
            let mut changed = Flash::new(3, ERASED);
            changed.records = flash.records.clone();
            changed.records[0][1][word] ^= 1 << 7;
            assert!(same(kept(&changed), value(1)), "{word}");
        }
    }

    // TESTS: REQ-BOOT-006
    #[test]
    fn erased_flash_holds_no_record() {
        let [least, trial, number, sum] = ERASED;
        assert_ne!(sum, check([least, trial, number]));
    }

    /// Whatever write or erase the power fails in, and whatever that leaves,
    /// the next start reads what was kept before or what was being kept,
    /// and keeping goes on from there.
    // TESTS: REQ-BOOT-006
    #[test]
    fn a_loss_of_power_leaves_the_old_words_or_the_new() {
        const SLOTS: usize = 3;
        const VALUES: u32 = 12;
        for (fill, stuck) in [(ERASED, false), ([0; 4], false), (ERASED, true)] {
            // As many operations as the values take without a cut.
            let mut whole = Flash::new(SLOTS, fill);
            whole.stuck = [stuck; 2];
            for n in 1..=VALUES {
                keep(&mut whole, value(n));
            }
            for cut in 0..whole.done {
                for how in 0..CUT.len() {
                    let mut flash = Flash::new(SLOTS, fill);
                    flash.stuck = [stuck; 2];
                    flash.cut = Some((cut, how));
                    let mut n = 0;
                    while flash.done <= cut {
                        n += 1;
                        keep(&mut flash, value(n));
                    }
                    // The power comes back.
                    flash.cut = None;
                    let read = kept(&flash);
                    assert!(
                        same(read, value(n - 1)) || same(read, value(n)),
                        "cut {cut} in the way {how}"
                    );
                    for m in n + 1..=n + 2 * SLOTS as u32 + 1 {
                        keep(&mut flash, value(m));
                        assert!(same(kept(&flash), value(m)), "cut {cut} in the way {how}");
                    }
                }
            }
        }
    }
}
