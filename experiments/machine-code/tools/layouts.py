#!/usr/bin/env python3
"""Tries wrong layouts against the proofs about functions of the core.

Each case changes one thing in the description of how the core's data lies
in memory (lean/MC/Proof/Layout.lean), in every place of that file, and
checks that file and the proofs of `set` and `fault` again. A proof that
still passes does not depend on what was changed. The proof of `fault`
builds on that of `set`, so it is checked only if that one passes.

Run after ./check.sh. One at a time it takes about twenty minutes;
`DERTOS_JOBS=n` tries n at once. The real files are not touched (`trial.py`).
"""
import sys

from trial import HERE, NOTHING, Trial, each

LAYOUT = "MC/Proof/Layout"

CASES = [
    ("state: sending 6 -> 5", [("  | .Sending _ => 6#32", "  | .Sending _ => 5#32")]),
    ("state: awaiting 7 -> 5", [("  | .Awaiting _ => 7#32", "  | .Awaiting _ => 5#32")]),
    ("state: sending 6 <-> awaiting 7",
     [("  | .Sending _ => 6#32\n  | .Awaiting _ => 7#32",
       "  | .Sending _ => 7#32\n  | .Awaiting _ => 6#32")]),
    ("state: faulted 4 -> 5", [("  | .Faulted => 4#32", "  | .Faulted => 5#32")]),
    ("state: runnable 2 <-> sleeping 3",
     [("  | .Runnable => 2#32\n  | .Sleeping _ => 3#32",
       "  | .Runnable => 3#32\n  | .Sleeping _ => 2#32")]),
    ("state: runnable 2 -> 8", [("  | .Runnable => 2#32", "  | .Runnable => 8#32")]),
    ("state: sleeping 3 -> 1", [("  | .Sleeping _ => 3#32", "  | .Sleeping _ => 1#32")]),
    ("state: sleeping 3 -> 9", [("  | .Sleeping _ => 3#32", "  | .Sleeping _ => 9#32")]),
    ("state: receiving with a limit 1 -> 8",
     [("  | .Receiving (some _) => 1#32", "  | .Receiving (some _) => 8#32")]),
    ("state: receiving 0 <-> receiving with a limit 1",
     [("  | .Receiving none => 0#32\n  | .Receiving (some _) => 1#32",
       "  | .Receiving none => 1#32\n  | .Receiving (some _) => 0#32")]),
    ("task: state at 24 -> 16", [("24#32", "16#32")]),
    ("task: partner at 32 -> 36", [("32#32", "36#32")]),
    ("task: fault policy at 56 -> 52", [("56#32", "52#32")]),
    ("task: notifications at 72 -> 68", [("72#32", "68#32")]),
    ("task: 80 bytes -> 72", [("80 * i", "72 * i"), ("table + 80#32", "table + 72#32")]),
    ("policy: stop 0 <-> halt 1",
     [("  | .Stop => s.word (a + 56#32) = 0#32\n  | .Halt => s.word (a + 56#32) = 1#32",
       "  | .Stop => s.word (a + 56#32) = 1#32\n  | .Halt => s.word (a + 56#32) = 0#32")]),
    ("policy: report 2 -> 1",
     [("    s.word (a + 56#32) = 2#32 ∧", "    s.word (a + 56#32) = 1#32 ∧")]),
    ("policy: report 2 -> 3",
     [("    s.word (a + 56#32) = 2#32 ∧", "    s.word (a + 56#32) = 3#32 ∧")]),
    ("policy: supervisor <-> bits",
     [("(s.word (a + 60#32)).toNat = supervisor.val ∧\n      s.word (a + 64#32) = bits.bv",
       "(s.word (a + 64#32)).toNat = supervisor.val ∧\n      s.word (a + 60#32) = bits.bv")]),
    ("effect: notification 2 -> 1",
     [("    s.word a = 2#32 ∧ (s.word (a + 4#32))", "    s.word a = 1#32 ∧ (s.word (a + 4#32))")]),
    ("effect: halt 5 -> 4", [("  | .Halt => s.word a = 5#32", "  | .Halt => s.word a = 4#32")]),
    ("effect: task <-> bits",
     [("(s.word (a + 4#32)).toNat = receiver.val ∧ s.word (a + 8#32) = bits.bv",
       "(s.word (a + 8#32)).toNat = receiver.val ∧ s.word (a + 4#32) = bits.bv")]),
]


# The files that are checked with a layout, in this order, and what the table
# calls each. A check that does not end is no rejection, and is said as such.
PROOFS = [(LAYOUT, "the layout's own lemmas"), ("MC/Proof/KernelSet", "`set`"),
          ("MC/Proof/KernelFault", "`fault`")]


def main():
    good = (HERE / f"lean/{LAYOUT}.lean").read_text()
    for _, changes in CASES:
        for old, _ in changes:
            assert old in good, old
    print("| Wrong in the layout | Rejected by |")
    print("|---|---|")

    def attempt(case):
        name, changes = case
        text = good
        for old, new in changes:
            text = text.replace(old, new)
        trial = Trial(LAYOUT, text)
        for module, by in PROOFS:
            verdict = trial.verdict(module, 300)
            if verdict is None:
                return f"| {name} | no end: {by} |"
            if not verdict:
                return f"| {name} | {by} |"
        return f"| {name} | nothing |"

    rows = list(each([NOTHING] + CASES, attempt))
    print("\n".join(rows))
    # A wrong layout that nothing rejects is a finding, written down in the
    # README. Only the file with nothing changed decides whether the run
    # counts.
    if not rows[0].endswith("| nothing |"):
        sys.exit("the proofs are rejected with nothing changed")


if __name__ == "__main__":
    main()
