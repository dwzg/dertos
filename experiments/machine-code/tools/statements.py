#!/usr/bin/env python3
"""Tries wrong statements of `started`, `get`, `saved` and of the walk through
a piece of `dertos_trap` against their bytes.

What these have to do is written by hand (lean/MC/Proof/KernelStarted.lean,
KernelGet.lean, KernelSaved.lean, KernelTrapWalk.lean). Each case changes one
thing in such a statement, in every place of the file where it is written,
and checks the file again. A proof that still passes does not depend on what
was changed.

Run after ./check.sh: `statements.py` for all, or with `started`, `get`,
`saved` or `walk`. One at a time it takes about twelve minutes for `started`,
three for `get`, three for `saved` and one for `walk`; `DERTOS_JOBS=n` tries
n at once. The real files are not touched (`trial.py`).
"""
import sys

from trial import HERE, NOTHING, Trial, each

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

# Of the walk's two theorems: `checked`, then `entered`, which uses it.
WALK = [
    ("`checked`: `a6` can differ afterwards -> `s2` can, and `a6` is as it was",
     [(".set 16#5 j16).set 17#5 j17).jump p", ".set 18#5 j16).set 17#5 j17).jump p"),
      ("15#5, 16#5, 17#5] : List Reg) in", "15#5, 18#5, 17#5] : List Reg) in")]),
    ("`checked`: 52 bytes of the frame can differ afterwards -> 48",
     [("(t.get 2#5 + 12#32) 52", "(t.get 2#5 + 12#32) 48"), ("(t.get 2#5 + 12#32, 52)", "(t.get 2#5 + 12#32, 48)")]),
    ("`checked`: the bytes that can differ begin at byte 12 of the frame -> at byte 16",
     [("(t.get 2#5 + 12#32) 52", "(t.get 2#5 + 16#32) 52"), ("(t.get 2#5 + 12#32, 52)", "(t.get 2#5 + 16#32, 52)")]),
    ("`checked`: the machine comes out at one of two places -> at the first",
     [("(p = 0x80004f72#32 ∨ p = 0x80005016#32) := by", "p = 0x80004f72#32 := by"),
      ("by first | exact Or.inl rfl | exact Or.inr rfl", "rfl")]),
    ("`entered`: `s3` can differ afterwards -> `s2` can, and `s3` is as it was",
     [(".set 19#5 j19)", ".set 18#5 j19)"), ("17#5, 19#5, 22#5", "17#5, 18#5, 22#5")]),
    ("`entered`: 317 bytes of the frame can differ afterwards -> 316",
     [(".patch (t.get 2#5 + 216#32) 317", ".patch (t.get 2#5 + 216#32) 316"),
      ("(t.get 2#5 + 216#32, 317)", "(t.get 2#5 + 216#32, 316)")]),
    ("`entered`: the machine comes out at one of five places -> not at the one in `Kernel::read`",
     [("∨ p = 0x8000617c#32 ∨ p = 0x8000431e#32)", "∨ p = 0x8000617c#32)"),
      ("exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))",
       "exact Or.inr (Or.inr (Or.inr rfl))")]),
    ("`entered`: 1104 bytes from the stack pointer on do not run past the end of the memory -> 1024",
     [("(t.get 2#5).toNat + 1104 ≤ 2 ^ 32", "(t.get 2#5).toNat + 1024 ≤ 2 ^ 32")]),
    ("`entered`: the address in `a1` is a multiple of four -> of two",
     [("(t.get 11#5).toNat % 4 = 0", "(t.get 11#5).toNat % 2 = 0")]),
]

PROOFS = {"started": ("KernelStarted", STARTED), "get": ("KernelGet", GET),
          "saved": ("KernelSaved", SAVED), "walk": ("KernelTrapWalk", WALK)}


# What the table says of a statement that Lean accepted, refused, or had not
# decided when its time was up. The last is no evidence, and fails the run.
SAID = {True: "no", False: "yes", None: "no end"}


def main():
    chosen = sys.argv[1:] or PROOFS
    cases = [(which, case) for which in chosen for case in [NOTHING] + PROOFS[which][1]]
    last, wrong = None, []
    for which, row, as_it_must_be in each(cases, attempt):
        if which != last:
            print(f"\n`{which}`\n")
            print("| Wrong in the statement | Places | Rejected |")
            print("|---|---|---|")
            last = which
        print(row, flush=True)
        if not as_it_must_be:
            wrong.append(row)
    sys.exit("\n".join(wrong) or 0)


def attempt(case):
    which, (name, edits) = case
    module = f"MC/Proof/{PROOFS[which][0]}"
    text, places = (HERE / f"lean/{module}.lean").read_text(), 0
    for old, new in edits:
        assert old in text, (name, old)
        places += text.count(old)
        text = text.replace(old, new)
    verdict = Trial(module, text).verdict(module, 900)
    row = f"| {name} | {places} | {SAID[verdict]} |"
    return which, row, verdict == (not edits)


if __name__ == "__main__":
    main()
