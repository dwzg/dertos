#!/usr/bin/env python3
"""Tries wrong statements of `started` against its bytes.

What `started` has to do is written by hand (lean/MC/Proof/KernelStarted.lean).
Each case changes one thing in that statement, in every place of the file
where it is written, and checks the file again. A proof that still passes
does not depend on what was changed.

Run after ./check.sh. Takes about twelve minutes. The file is put back.
"""
import pathlib
import subprocess

HERE = pathlib.Path(__file__).resolve().parent.parent
PROOF = HERE / "lean/MC/Proof/KernelStarted.lean"

CASES = [
    ("the stack's region is named at byte 36 -> 32", [("+ 36#32", "+ 32#32")]),
    ("an entry of the table of tasks has 48 bytes -> 40", [("48#32", "40#32")]),
    ("an entry of the table of regions has 20 bytes -> 24", [("20#32 *", "24#32 *")]),
    ("what the owner may do is in byte 17 -> 16", [("17#32", "16#32")]),
    ("code is marked 2 -> 1", [("2#8", "1#8")]),
    ("sixteen divides the end of the stack -> thirty-two", [("15#32", "31#32")]),
    ("the size is rounded down to 4 -> to 8", [("~~~3#32", "~~~7#32")]),
    ("the task is one of 2 -> one of 3", [("(s.get 14#5).toNat < 2 ∧", "(s.get 14#5).toNat < 3 ∧")]),
    ("the program counter is the region's word 8 -> 12", [("r + 8#32", "r + 12#32")]),
    ("29 registers of zero (116 bytes) -> 30 (120)", [("116", "120")]),
    ("the program counter is returned at byte 128 -> 124", [("128#32", "124#32")]),
    ("the stack pointer is returned at byte 8 -> 4, the zero at 4 -> 8",
     [("u.word (s.get 10#5 + 4#32) = 0#32", "u.word (s.get 10#5 + 8#32) = 0#32"),
      ("u.word (s.get 10#5 + 8#32) = sp", "u.word (s.get 10#5 + 4#32) = sp")]),
    ("a result is marked 1 -> 2", [("u.word (s.get 10#5) = 1#32", "u.word (s.get 10#5) = 2#32")]),
    ("no result is marked 0 -> 1", [("| none => u.word (s.get 10#5) = 0#32", "| none => u.word (s.get 10#5) = 1#32")]),
    ("memory is as it was but for 132 bytes of the result -> 128",
     [("132 ≤ (x - s.get 10#5).toNat → u.mem x = s.mem x", "128 ≤ (x - s.get 10#5).toNat → u.mem x = s.mem x")]),
]

def main():
    good = PROOF.read_text()
    print("| Wrong in the statement | Places | Rejected |")
    print("|---|---|---|")
    try:
        for name, edits in CASES:
            text, places = good, 0
            for old, new in edits:
                assert old in text, (name, old)
                places += text.count(old)
                text = text.replace(old, new)
            PROOF.write_text(text)
            run = subprocess.run([HERE / "check.sh", "MC/Proof/KernelStarted"],
                                 capture_output=True, text=True, timeout=900)
            out = run.stdout + run.stderr
            rejected = run.returncode != 0 or "error" in out or "sorry" in out
            print(f"| {name} | {places} | {'yes' if rejected else 'no'} |", flush=True)
    finally:
        PROOF.write_text(good)


if __name__ == "__main__":
    main()
