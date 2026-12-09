#!/usr/bin/env python3
"""loops.py <program> <symbol> <Name>: theorems about the loops of a function,
stated and proven without a person.

For every loop of the function `symbol` in `program` that calls nothing
and leaves to one place, and that stores nothing or stores in one way (see
below), the tool writes a theorem: from the head of the loop the machine
comes to the place after it, with the memory as it was and every register
as it was, but for the registers that the loop writes and the bytes that
it can store to. What those hold is not said: that is what a person adds
who needs it. The theorem is what lets a walk through the function go on
behind the loop.

A proof is tried in one of two forms, the second if the first is not there
or does not pass. Each loop has a file of its own for that, and as many
loops are tried at once as `DERTOS_JOBS` says (`trial.py`):

counted   The loop goes round from a `bne` of a register that one `addi`
          of the loop moves by a constant, and of one that the loop leaves
          alone. Induction over the rounds that are left; the theorem
          assumes that the two registers are so many steps apart. The sum
          may also be made in a second register and copied back.
          A loop of this form may store, if every store goes through one
          register that the loop moves by a constant once in every round,
          after the stores, and to a place within that constant from it.
          The bytes that the theorem leaves open are then one such step
          for every round, from where that register pointed; the theorem
          assumes that the code is none of them.
unrolled  The walk begins where the straight code before the loop begins,
          and goes round as often as the values it meets say. That ends
          for a loop whose count is in the code, as it is for the tables
          of a system whose tasks are fixed, and for one that this machine
          leaves in the first round.

The theorems that Lean accepts are written to
`lean/MC/Proof/<Name>Loops.lean`, which is then checked like every other
file; for every other loop the tool says why it has none. Everything here
is a hint: what counts is what Lean checks.

Lean also accepts a statement that says nothing. So for every theorem the
tool tries a wrong one as well: the same, with one register left out that
the loop writes on every way through it; and for a loop that stores a
second one, with the bytes of one round left out. Lean must refuse each.
"""
import re
import subprocess
import sys

import outline
from trial import Trial, each, HERE

REG = outline.REG
# What the machine of the proofs has no instruction for.
UNKNOWN = {".insn", "ebreak", "ecall", "mret", "wfi", "nop"}
SECONDS = 600


def loops_of(program, symbol):
    """The function's instructions and its loops, each with what a
    statement about it needs."""
    name, code = outline.function(program, symbol)
    succ = outline.flow(code)
    dom, pred = outline.dominators(code[0][0], succ)
    at = {a: (op, args) for a, op, args in code}
    found = outline.loops(code[0][0], succ)
    result = []
    for head in sorted(found):
        body = found[head]["body"]
        writes = {}
        for a in sorted(body):
            if (r := outline.written(*at[a])):
                writes.setdefault(r, []).append(a)
        result.append({
            "head": head,
            "body": body,
            "round": found[head]["round"],
            "leaves": sorted({n for a in body for n in succ[a] if n not in body}),
            "exits": sorted(a for a in body if any(n not in body for n in succ[a])),
            "writes": writes,
            "stores": [a for a in body if at[a][0] in outline.STORE],
            "calls": [a for a in body if at[a][0] in ("jal", "jalr") and outline.written(*at[a]) == "ra"],
            "ends": [a for a in body if not succ[a]],
            "unknown": [a for a in body if at[a][0] in UNKNOWN],
            "inside": [h for h in found if h != head and found[h]["body"] < body],
        })
    return name, code, at, succ, pred, dom, result


def why_not(loop, at, dom):
    """Why the tool states nothing about a loop, if it does not."""
    if loop["calls"]:
        return "it calls a function"
    if loop["unknown"]:
        return "it has an instruction that the machine does not have"
    if loop["ends"]:
        return "it returns or jumps away"
    if len(loop["leaves"]) != 1:
        return f"it leaves to {len(loop['leaves'])} places"
    if loop["inside"]:
        return "it has a loop inside"
    if loop["stores"] and not (through(loop, at, dom) and counter(loop, at, dom)):
        return f"it stores ({len(loop['stores'])} instructions), and not as a loop that counts, through a register that it moves"
    return None


def counter(loop, at, dom):
    """The register that counts the rounds, the one it runs up to, and the
    step, if the loop goes round as the form `counted` needs."""
    if len(loop["round"]) != 1 or loop["exits"] != loop["round"]:
        return None
    back = loop["round"][0]
    op, args = at[back]
    if op != "bne":
        return None
    pair = args.split(",")[:2]
    for moved, fixed in (pair, pair[::-1]):
        if fixed in loop["writes"] or len(loop["writes"].get(moved, [])) != 1:
            continue
        add = loop["writes"][moved][0]
        op, args = at[add]
        fields = args.split(",")
        # `addi r,p,n`, or its short form `addi r,n`.
        if op != "addi" or len(fields) not in (2, 3) or add not in dom[back]:
            continue
        count = fields[-2]
        if count != moved:
            # The sum is made in `moved` and copied back before the next round.
            copies = loop["writes"].get(count, [])
            if (len(copies) != 1 or at[copies[0]] != ("mv", f"{count},{moved}")
                    or add not in dom[copies[0]] or copies[0] not in dom[back]):
                continue
        step = int(fields[-1], 0)
        if step > 0:
            return count, fixed, step
    return None


WIDTH = {"sw": 4, "swsp": 4, "sh": 2, "sb": 1}


def through(loop, at, dom):
    """The register through which the loop stores and the constant by which
    it moves that register, if every store is of this kind: it goes to a
    place within that constant from the register, and the register is
    moved after it, once in every round."""
    places = [re.fullmatch(r"\w+,(-?\d+)\((\w+)\)", at[a][1]) for a in loop["stores"]]
    if not places or not all(places) or len({m.group(2) for m in places}) != 1:
        return None
    base = places[0].group(2)
    if len(loop["writes"].get(base, [])) != 1:
        return None
    move = loop["writes"][base][0]
    op, args = at[move]
    fields = args.split(",")
    if op != "addi" or fields[:-1] not in ([base], [base, base]):
        return None
    step = int(fields[-1], 0)
    if any(move not in dom[back] for back in loop["round"]):
        return None
    for a, m in zip(loop["stores"], places):
        if a not in dom[move] or not 0 <= int(m.group(1)) <= step - WIDTH[at[a][0]]:
            return None
    return base, step


def run_before(head, loop, at, succ, pred):
    """Where the straight code before the loop begins, and the registers
    it writes: instructions that are reached from one place only and go on
    to one place only, without a store or a call."""
    start, written = head, set()
    for _ in range(16):
        before = [p for p in pred[start] if p not in loop["body"]]
        if len(before) != 1 or len(pred[start]) - (start == head) * len(loop["round"]) != 1:
            break
        p = before[0]
        op, args = at[p]
        if (len(succ[p]) != 1 or op in outline.STORE or op in UNKNOWN or op in outline.BRANCH
                or op in ("jal", "jalr", "j", "jr")):
            break
        start = p
        if (r := outline.written(op, args)):
            written.add(r)
    return start, written


def state(registers, leave, area=None):
    """The state that is left: `t` with these registers written, and with
    the bytes of `area` (where it begins, how many) rewritten."""
    text = f"(t.patch ({area[0]}) ({area[1]}) f)" if area else "t"
    for r in registers:
        text = f"({text}.set {r}#5 j{r})"
    return f"{text}.jump 0x{leave:08x}#32"


def close(registers, area=None):
    """The end of every way: the state that was reached is the one stated."""
    blanks = "".join("_, " for _ in registers) + ("_, " if area else "")
    listed = ", ".join(f"{r}#5" for r in registers)
    proof = f"by only_wrote ([{listed}] : List Reg)" + (f" in {area[0]}, {area[1]}" if area else "")
    return f"exact ⟨{blanks}{proof}⟩" if blanks else f"exact ({proof})"


def post(registers, leave, area=None):
    names = " ".join((["f"] if area else []) + [f"j{r}" for r in registers])
    return (f"∃ {names}, " if names else "") + f"u = {state(registers, leave, area)}"


def always(loop, dom):
    """A register that the loop writes on every way through it: before
    every place from which it leaves."""
    for register, places in sorted(loop["writes"].items()):
        if any(all(place in dom[leave] for leave in loop["exits"]) for place in places):
            return register
    return None


# How many rounds the bytes are of, in the statement, in its first case and in
# its second: as they are, and in the wrong statement that is a round short.
ROUNDS = {False: ("(k + 1)", "(0 + 1)", "(k + 1 + 1)"), True: ("k", "0", "(k + 1)")}


def counted(loop, at, dom, without=None, short=False):
    """The theorem by induction over the rounds, if the loop counts; as a
    wrong statement, with the register `without` left out, or with the
    bytes of one round left out (`short`)."""
    found = counter(loop, at, dom)
    store = through(loop, at, dom) if loop["stores"] else None
    if not found or (loop["stores"] and not store):
        return None
    moved, fixed, step = found
    head, leave = loop["head"], loop["leaves"][0]
    registers = sorted(REG.index(r) for r in loop["writes"] if r != without)
    names = ", ".join((["f"] if store else []) + [f"j{r}" for r in registers])
    took = f"rintro u ⟨{names}, rfl⟩" if names else "rintro u rfl"
    said, apart, code, rest = f"`{moved}` goes by {step} up to `{fixed}`", "", "", ""
    area = lambda rounds: None
    if store:
        base, width = store
        pointer = f"t.get {REG.index(base)}#5"
        # The bytes of so many rounds: of one round less in the wrong statement.
        area = lambda rounds: (pointer, f"{width} * {ROUNDS[short][rounds]}")
        said += f"; it stores through `{base}`, which goes by {width}"
        apart = f"\n    Apart entry code.size ({pointer}) ({width} * (k + 1)) →"
        code, rest = " hcode", " (by tidy; exact hcode.rest)"
    return f"""/-- The loop at 0x{head:x}, {len(loop["body"])} instructions: {said}. -/
theorem loop_{head:x} (k : Nat) : ∀ t : State, Loaded t.mem entry code → t.pc = 0x{head:08x}#32 →
    Steps (t.get {REG.index(moved)}#5) (t.get {REG.index(fixed)}#5) {step} (k + 1) →{apart}
    Leads t fun u => {post(registers, leave, area(0))} := by
  induction k with
  | zero =>
    intro t hload hpc h{code}
    have arrives := h.last
    have arrives' := h.last'
    mstep
    walk_all 0x{leave:08x}#32, 0x{head:08x}#32
    all_goals (arrive; {close(registers, area(1))})
  | succ k ih =>
    intro t hload hpc h{code}
    have goes := h.more (by decide)
    have goes' := h.more' (by decide)
    mstep
    walk_all 0x{leave:08x}#32, 0x{head:08x}#32
    all_goals (
      refine Leads.then (ih _ (by is_loaded) (by tidy) (by tidy; exact h.next){rest}) ?_
      {took}
      arrive
      {close(registers, area(2))})
"""


def unrolled(loop, at, succ, pred, without=None):
    """The theorem by walking from the straight code before the loop; as a
    wrong statement, with the register `without` left out."""
    if loop["stores"]:
        return None
    head, leave = loop["head"], loop["leaves"][0]
    start, before = run_before(head, loop, at, succ, pred)
    registers = sorted(REG.index(r) for r in (set(loop["writes"]) | before) - {without})
    where = f"from 0x{start:x}, where the straight code before it begins" if start != head else "from its head"
    return f"""/-- The loop at 0x{head:x}, {len(loop["body"])} instructions, {where}. -/
theorem loop_{head:x} (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x{start:08x}#32) :
    Leads t fun u => {post(registers, leave)} := by
  mstep
  walk_all 0x{leave:08x}#32
  all_goals (arrive; {close(registers)})
"""


def main():
    program, symbol, Name = sys.argv[1:4]
    name, code, at, succ, pred, dom, loops = loops_of(program, symbol)
    head_of_file = f"""import MC.Image.{Name}

/-! Generated by `tools/loops.py`: the loops of `{symbol}` that call nothing
and leave to one place, and that store nothing or only through a register
that they move. Each theorem says that the machine comes from the loop to
the place after it, with the memory as it was and with every register as
it was, but for the registers that the loop writes and the bytes that it
can store to; what those hold is not said. Statements and proofs are the
tool's. -/

set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 4000
-- A walk round a loop is long, and one that does not end is ended by the tool.
set_option maxHeartbeats 4000000

open MC MC.Image.{Name}

namespace MC.Proof.{Name}Loops

"""
    cases = []
    for loop in loops:
        loop["why"] = why_not(loop, at, dom)
        if loop["why"]:
            continue
        forms = [("counted", counted(loop, at, dom)), ("unrolled", unrolled(loop, at, succ, pred))]
        cases.append((loop, [(form, text) for form, text in forms if text]))

    def accepted(loop, text):
        """Whether Lean accepts a theorem about a loop, in a file of its own."""
        module = f"MC/Proof/{Name}Loop{loop['head']:x}"
        trial = Trial(module, head_of_file + text + f"\nend MC.Proof.{Name}Loops\n")
        return trial.passes(module, SECONDS)

    def verdict(case):
        """The first form of proof that Lean accepts for a loop, if any,
        and whether it also accepts each wrong statement in that form."""
        loop, forms = case
        for form, text in forms:
            if accepted(loop, text):
                wrong = []
                if (without := always(loop, dom)):
                    wrong.append(counted(loop, at, dom, without) if form == "counted"
                                 else unrolled(loop, at, succ, pred, without))
                if loop["stores"]:
                    wrong.append(counted(loop, at, dom, short=True))
                return form, text, [accepted(loop, text) for text in wrong]
        return None

    proven = {loop["head"]: found for (loop, _), found in zip(cases, each(cases, verdict)) if found}

    print(f"{name}: {len(code)} instructions, {len(loops)} loops")
    for loop in loops:
        form = proven.get(loop["head"], (None,))[0]
        said = f"proven, {form}" if form else "nothing stated: " + (loop["why"] or "no form of proof passed")
        print(f"  0x{loop['head']:x}, {len(loop['body'])} instructions: {said}")
    forms = [form for form, _, _ in proven.values()]
    print(f"{len(proven)} of {len(loops)} loops have a theorem: "
          f"{forms.count('counted')} counted, {forms.count('unrolled')} unrolled")
    wrong = [passed for _, _, tried in proven.values() for passed in tried]
    none = sum(not tried for _, _, tried in proven.values())
    print(f"{wrong.count(False)} wrong statements, each a register or the bytes of a round short, rejected; "
          f"{wrong.count(True)} accepted; {none} loops without one")

    text = head_of_file + "\n".join(proven[head][1] for head in sorted(proven))
    text += "\n" + "".join(f"#print axioms loop_{head:x}\n" for head in sorted(proven))
    module = f"MC/Proof/{Name}Loops"
    (HERE / f"lean/{module}.lean").write_text(text + f"\nend MC.Proof.{Name}Loops\n")
    # The file as a whole, and what its theorems rest on.
    run = subprocess.run([HERE / "check.sh", module], capture_output=True, text=True)
    said = run.stdout + run.stderr
    rest_on = set(re.findall(r"depends on axioms: \[([^\]]*)\]", said.replace("\n", " ")))
    print(f"the file is {'accepted' if run.returncode == 0 and 'error' not in said else 'REFUSED'};"
          f" its theorems rest on: {'; '.join(sorted(rest_on))}")
    sys.exit(run.returncode != 0 or "error" in said or True in wrong)


if __name__ == "__main__":
    main()
