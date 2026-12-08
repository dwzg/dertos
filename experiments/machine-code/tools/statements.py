#!/usr/bin/env python3
"""Tries wrong statements of `started`, `get` and `saved` against their bytes.

What these three have to do is written by hand (lean/MC/Proof/KernelStarted.lean,
KernelGet.lean, KernelSaved.lean). Each case changes one thing in such a
statement, in every place of the file where it is written, and checks the
file again. A proof that still passes does not depend on what was changed.

Run after ./check.sh: `statements.py` for all, or with `started`, `get` or
`saved`. Takes about twelve minutes for `started`, three for `get` and three
for `saved`. The files are put back.
"""
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent.parent

STARTED = [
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

GET = [
    ("the second copy lies 128 bytes after the first -> 124",
     [("p + 128#32 + BitVec.ofNat 32 i", "p + 124#32 + BitVec.ofNat 32 i")]),
    ("a copy has 128 bytes -> 124", [("∀ i, i < 128 → m (p", "∀ i, i < 124 → m (p")]),
    ("a copy has 128 bytes -> 132", [("∀ i, i < 128 → m (p", "∀ i, i < 132 → m (p")]),
    ("the second copy is the first with every bit inverted -> the first",
     [("= ~~~m (p + BitVec.ofNat 32 i)", "= m (p + BitVec.ofNat 32 i)")]),
    ("a value is marked 1 -> 2", [("u.word (s.get 10#5) = 1#32", "u.word (s.get 10#5) = 2#32")]),
    ("no value is marked 0 -> 1", [("u.word (s.get 10#5) = 0#32", "u.word (s.get 10#5) = 1#32")]),
    ("the value is returned from byte 4 on -> from byte 8 on",
     [("u.mem (s.get 10#5 + 4#32 + BitVec.ofNat 32 i)", "u.mem (s.get 10#5 + 8#32 + BitVec.ofNat 32 i)")]),
    ("128 bytes are returned -> 132",
     [("∀ i, i < 128 →\n    u.mem (s.get 10#5", "∀ i, i < 132 →\n    u.mem (s.get 10#5")]),
    ("what is returned is the first copy -> the second",
     [("= s.mem (s.get 11#5 + BitVec.ofNat 32 i)", "= s.mem (s.get 11#5 + 128#32 + BitVec.ofNat 32 i)")]),
    ("memory is as it was but for 132 bytes of the result -> 128",
     [("132 ≤ (x - s.get 10#5).toNat →", "128 ≤ (x - s.get 10#5).toNat →")]),
    ("memory is as it was but for a frame of 272 bytes -> 256",
     [("∀ x, 272 ≤ (x - (s.get 2#5 - 272#32)).toNat → 132", "∀ x, 256 ≤ (x - (s.get 2#5 - 256#32)).toNat → 132")]),
    ("the machine returns to the address in ra -> in t0",
     [("u.pc = s.get 1#5 &&& ~~~1#32", "u.pc = s.get 5#5 &&& ~~~1#32")]),
]

SAVED = [
    ("the registers are kept from 0x80100138 on -> from 0x80100038 on", [("0x80100138#32", "0x80100038#32")]),
    ("the two copies of a task's registers take 256 bytes -> 128", [("(tid <<< 8)", "(tid <<< 7)")]),
    ("there are two tasks -> three", [("1#32 < s.get 11#5 →", "2#32 < s.get 11#5 →")]),
    ("no task is marked 0 -> 1", [("u.word (s.get 10#5) = 0#32", "u.word (s.get 10#5) = 1#32")]),
    ("the registers are returned from byte 4 on -> from byte 0 on",
     [("u.mem (s.get 10#5 + 4#32 + BitVec.ofNat 32 i)", "u.mem (s.get 10#5 + BitVec.ofNat 32 i)")]),
    ("the reason for the halt is 4 -> 3", [("u.get 12#5 = 4#32", "u.get 12#5 = 3#32")]),
    ("the board is the word at 0x80100090 -> at 0x80100094", [("u.get 10#5 = s.word 0x80100090#32", "u.get 10#5 = s.word 0x80100094#32")]),
    ("`halt` is at 0x80006488 -> the machine returns to the caller",
     [("u.pc = 0x80006488#32", "u.pc = s.get 1#5 &&& ~~~1#32")]),
    ("memory is as it was but for 416 bytes of stack -> 144, the frame of `saved` alone",
     [("∀ x, 416 ≤ (x - (s.get 2#5 - 416#32)).toNat → 132", "∀ x, 144 ≤ (x - (s.get 2#5 - 144#32)).toNat → 132")]),
]

PROOFS = {"started": ("KernelStarted", STARTED), "get": ("KernelGet", GET),
          "saved": ("KernelSaved", SAVED)}


def main():
    for which in sys.argv[1:] or PROOFS:
        file, cases = PROOFS[which]
        print(f"\n`{which}`\n")
        attempt(HERE / f"lean/MC/Proof/{file}.lean", f"MC/Proof/{file}", cases)


def attempt(proof, target, cases):
    good = proof.read_text()
    print("| Wrong in the statement | Places | Rejected |")
    print("|---|---|---|")
    try:
        for name, edits in cases:
            text, places = good, 0
            for old, new in edits:
                assert old in text, (name, old)
                places += text.count(old)
                text = text.replace(old, new)
            proof.write_text(text)
            run = subprocess.run([HERE / "check.sh", target],
                                 capture_output=True, text=True, timeout=900)
            out = run.stdout + run.stderr
            rejected = run.returncode != 0 or "error" in out or "sorry" in out
            print(f"| {name} | {places} | {'yes' if rejected else 'no'} |", flush=True)
    finally:
        proof.write_text(good)


if __name__ == "__main__":
    main()
