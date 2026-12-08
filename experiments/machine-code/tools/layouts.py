#!/usr/bin/env python3
"""Tries wrong layouts against the proofs about functions of the core.

Each case changes one thing in the description of how the core's data lies
in memory (lean/MC/Proof/Layout.lean), in every place of that file, and
checks that file and the proofs of `set` and `fault` again. A proof that
still passes does not depend on what was changed. The proof of `fault`
builds on that of `set`, so it is checked only if that one passes.

Run after ./check.sh. Takes about twenty minutes. The file is put back.
"""
import pathlib
import subprocess

HERE = pathlib.Path(__file__).resolve().parent.parent
LAYOUT = HERE / "lean/MC/Proof/Layout.lean"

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


def passes(module):
    try:
        run = subprocess.run([HERE / "check.sh", module], capture_output=True, text=True,
                             timeout=300)
    except subprocess.TimeoutExpired:
        return False
    out = run.stdout + run.stderr
    return run.returncode == 0 and "error" not in out and "sorryAx" not in out


def main():
    good = LAYOUT.read_text()
    for _, changes in CASES:
        for old, _ in changes:
            assert old in good, old
    print("| Wrong in the layout | Rejected by |")
    print("|---|---|")
    try:
        for name, changes in CASES:
            text = good
            for old, new in changes:
                text = text.replace(old, new)
            LAYOUT.write_text(text)
            if not passes("MC/Proof/Layout"):
                verdict = "the layout's own lemmas"
            elif not passes("MC/Proof/KernelSet"):
                verdict = "`set`"
            elif not passes("MC/Proof/KernelFault"):
                verdict = "`fault`"
            else:
                verdict = "nothing"
            print(f"| {name} | {verdict} |", flush=True)
    finally:
        LAYOUT.write_text(good)
        for module in ("MC/Proof/Layout", "MC/Proof/KernelSet", "MC/Proof/KernelFault"):
            assert passes(module), module


if __name__ == "__main__":
    main()
