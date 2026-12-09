#!/usr/bin/env python3
"""loops.py <program> <symbol> <Name>: theorems about the loops of a function,
stated and proven without a person.

For every loop of the function `symbol` in `program` that calls nothing,
the tool tries to write a theorem: from the loop the machine comes to a
place after it, with every register and every byte of memory as it was,
but for the registers that the loop writes and the bytes that it can store
to. What those hold is not said: that is what a person adds who needs it.
The theorem is what lets a walk through the function go on behind the loop.

A proof is tried in one of three forms, the second and the third from up to
three places, until Lean accepts one. Each loop has a file of its own for that,
and as many loops are tried at once as `DERTOS_JOBS` says (`trial.py`):

counted   The loop goes round from a `bne` of a register that one `addi`
          of the loop moves by a constant, and of one that the loop leaves
          alone; that is its only way out. Induction over the rounds that
          are left; the theorem assumes that the two registers are so many
          steps apart. The sum may also be made in a second register and
          copied back.
          A loop of this form may store, if every store goes through one
          register that the loop moves by a constant once in every round,
          after the stores, and to a place within that constant from it.
          A store may be on some ways through the round only.
          The bytes that the theorem leaves open are then one such step
          for every round, from where that register pointed; the theorem
          assumes that the code is none of them.
unrolled  The walk goes round as often as the values it meets say. That
          ends for a loop whose count is in the code, as it is for the
          tables of a system whose tasks are fixed, and for one that this
          machine leaves in the first round. The walk begins where the
          straight code before the loop begins; if that fails, further
          back, with the stores of that code in the statement; and if that
          fails, at the loop itself.
          Such a loop may leave to several places: the theorem then says
          that the machine comes to one of them. It may store, if the
          tool finds for every store a register of the state at the start
          that it goes through at a constant distance; the bytes left
          open are then those that lie between the stores through one
          register.
rounds    A walk that goes round goes every way through the second round
          once for every way through the first: twenty ways are four
          hundred. So here every round has a theorem of its own, which
          walks one round from the head of the loop and, where it comes
          to the head again, goes on by the theorem of the next round.
          What tells the rounds apart is what the tool knows of the
          registers at the head: those that hold a constant on every way
          there. Each round's theorem assumes its constants; the walk
          before it shows them. Two to four rounds are tried.

A loop of the first two forms may have loops inside that have a theorem
already: the walk stops at each and goes on behind it. For an inner loop
that counts, the theorem assumes what that loop's theorem assumes, said of
the registers at the start, and only for the case that the branches which
lead to the inner loop go that way, as far as the tool can say them of
those registers. In the form `counted` that has to be said of registers
that the outer loop leaves alone, so that it holds in every round.

The theorems that Lean accepts are written to
`lean/MC/Proof/<Name>Loops.lean`, which is then checked like every other
file; for every other loop the tool says why it has none. Everything here
is a hint: what counts is what Lean checks.

Lean also accepts a statement that says nothing. So for every theorem the
tool tries wrong ones as well: the same with one register left out that
the loop writes on every way through it; for a loop that stores, with the
bytes of one round or the last byte of an area left out; for one that
leaves to several places, with one place left out; for one with a loop
inside that counts, with nothing assumed of what that loop counts. Lean
must refuse each.
"""
import re
import subprocess
import sys

import outline
from trial import Trial, each, HERE

REG = outline.REG
# What the machine of the proofs has no instruction for.
UNKNOWN = {".insn", "ebreak", "ecall", "mret", "wfi", "nop"}
WIDTH = {"sw": 4, "swsp": 4, "sh": 2, "sb": 1}
# The `value,offset(base)` of a store.
PLACE = re.compile(r"\w+,(-?\d+)\((\w+)\)")
SECONDS = 600
# How many values a register may be known to hold at one place, one for each way there.
SEVERAL = 4
# How many rounds of a loop get a theorem each.
MOST = 4


class Function:
    """A function of an image: its instructions, where each can go on to,
    and its loops, each with what a statement about it needs."""

    def __init__(self, program, symbol):
        self.name, self.code = outline.function(program, symbol)
        self.succ = outline.flow(self.code)
        self.dom, self.pred = outline.dominators(self.code[0][0], self.succ)
        self.at = {a: (op, args) for a, op, args in self.code}
        found = outline.loops(self.code[0][0], self.succ)
        self.loops = {}
        for head in sorted(found):
            body = found[head]["body"]
            writes = {}
            for a in sorted(body):
                if (r := outline.written(*self.at[a])):
                    writes.setdefault(r, []).append(a)
            self.loops[head] = {
                "head": head,
                "body": body,
                "round": found[head]["round"],
                "leaves": sorted({self.end(n) for a in body for n in self.succ[a] if n not in body}),
                "exits": sorted(a for a in body if any(n not in body for n in self.succ[a])),
                "writes": writes,
                "stores": [a for a in sorted(body) if self.at[a][0] in outline.STORE],
                "calls": [a for a in body if self.calls(a)],
                "ends": [a for a in body if not self.succ[a]],
                "unknown": [a for a in body if self.at[a][0] in UNKNOWN],
                "inside": [h for h in sorted(found) if h != head and found[h]["body"] < body],
            }

    def calls(self, a):
        op, args = self.at[a]
        return op in ("jal", "jalr") and outline.written(op, args) == "ra"

    def jumps(self, a):
        op, args = self.at.get(a, ("", ""))
        return op == "j" or (op == "jal" and args.startswith("zero,"))

    def end(self, a):
        """Where the machine is after the jumps without a condition that
        begin at `a`: a way out of a loop often is one jump to where
        several ways meet."""
        seen = set()
        while self.jumps(a) and a not in seen:
            seen.add(a)
            a = outline.target(self.at[a][1])
        return a

    def depth(self, loop):
        return 1 + max((self.depth(self.loops[h]) for h in loop["inside"]), default=0)


def why_not(f, loop):
    """Why the tool tries nothing for a loop, if it does not."""
    if loop["calls"]:
        return "it calls a function"
    if loop["unknown"]:
        return "it has an instruction that the machine does not have"
    if loop["ends"]:
        return "it returns or jumps away"
    if not loop["leaves"]:
        return "it leaves to no place"
    return None


def counter(f, loop):
    """The register that counts the rounds, the one it runs up to, and the
    step, if the loop goes round as the form `counted` needs."""
    if len(loop["round"]) != 1 or loop["exits"] != loop["round"]:
        return None
    back = loop["round"][0]
    op, args = f.at[back]
    if op != "bne":
        return None
    pair = args.split(",")[:2]
    for moved, fixed in (pair, pair[::-1]):
        if fixed in loop["writes"] or len(loop["writes"].get(moved, [])) != 1:
            continue
        add = loop["writes"][moved][0]
        op, args = f.at[add]
        fields = args.split(",")
        # `addi r,p,n`, or its short form `addi r,n`.
        if op != "addi" or len(fields) not in (2, 3) or add not in f.dom[back]:
            continue
        count = fields[-2]
        if count != moved:
            # The sum is made in `moved` and copied back before the next round.
            copies = loop["writes"].get(count, [])
            if (len(copies) != 1 or f.at[copies[0]] != ("mv", f"{count},{moved}")
                    or add not in f.dom[copies[0]] or copies[0] not in f.dom[back]):
                continue
        step = int(fields[-1], 0)
        if step > 0:
            return count, fixed, step
    return None


def through(f, loop):
    """The register through which the loop stores and the constant by which
    it moves that register, if every store is of this kind: it goes to a
    place within that constant from the register, and the register is
    moved once in every round, with no store behind that in the round."""
    places = [PLACE.fullmatch(f.at[a][1]) for a in loop["stores"]]
    if not places or not all(places) or len({m.group(2) for m in places}) != 1:
        return None
    base = places[0].group(2)
    if len(loop["writes"].get(base, [])) != 1:
        return None
    move = loop["writes"][base][0]
    op, args = f.at[move]
    fields = args.split(",")
    if op != "addi" or fields[:-1] not in ([base], [base, base]):
        return None
    step = int(fields[-1], 0)
    if any(move not in f.dom[back] for back in loop["round"]):
        return None
    # What the machine can come to from the move before the round is over.
    behind, todo = set(), [move]
    while todo:
        for n in f.succ[todo.pop()]:
            if n in loop["body"] and n != loop["head"] and n not in behind:
                behind.add(n)
                todo.append(n)
    for a, m in zip(loop["stores"], places):
        if a in behind or not 0 <= int(m.group(1)) <= step - WIDTH[f.at[a][0]]:
            return None
    return base, step


def before(f, loop, stores):
    """The straight code before the loop, in its order: instructions that
    are reached from one place only and go on to one place only, without a
    call and, unless `stores`, without a store."""
    start, run = loop["head"], []
    for _ in range(32):
        outside = [p for p in f.pred[start] if p not in loop["body"]]
        if len(outside) != 1 or len(f.pred[start]) - (start == loop["head"]) * len(loop["round"]) != 1:
            break
        p = outside[0]
        op, args = f.at[p]
        if (len(f.succ[p]) != 1 or op in UNKNOWN or op in outline.BRANCH or op in ("jal", "jalr", "j", "jr")
                or (op in outline.STORE and not stores)):
            break
        start = p
        run.insert(0, p)
    return run


def values(f, start, region, cut=(), given={}):
    """What every register holds where the machine comes to an instruction
    of `region` from `start`, as far as the tool can say it: one of a few
    registers of the state at `start`, or zero, and a constant added. A
    value that it cannot say is `None`. The ways in `cut` are not gone;
    the registers of `given` hold those constants at `start`."""
    def after(held, op, args):
        r = outline.written(op, args)
        if not r:
            return held
        fields, new = args.split(","), None
        if op == "mv":
            new = held[fields[1]]
        elif op == "li":
            new = frozenset({("zero", int(fields[1], 0))})
        elif op in ("addi", "addi4spn", "addi16sp") and held[fields[-2]] is not None:
            new = frozenset((root, c + int(fields[-1], 0)) for root, c in held[fields[-2]])
        return {**held, r: new}

    def both(a, b):
        if a is None or b is None or len(a | b) > SEVERAL:
            return None
        return a | b

    known = {start: {r: frozenset({("zero", given[r]) if r in given else (r, 0)}) for r in REG}}
    todo = [start]
    while todo:
        a = todo.pop()
        out = after(known[a], *f.at[a])
        for n in f.succ[a]:
            if n not in region or (a, n) in cut:
                continue
            new = out if n not in known else {r: both(known[n][r], out[r]) for r in REG}
            if new != known.get(n):
                known[n] = new
                todo.append(n)
    return known


def word(value):
    """A value of `values`, as Lean writes it once a state is in order."""
    root, c = value
    if root == "zero":
        return f"{c % 2 ** 32}#32"
    return f"t.get {REG.index(root)}#5" + (f" + {c % 2 ** 32}#32" if c else "")


def constants(held):
    """The registers that hold one constant, of what `values` says of a place."""
    return {r: next(iter(v))[1] for r, v in held.items()
            if r != "zero" and v is not None and len(v) == 1 and next(iter(v))[0] == "zero"}


def round_by_round(f, loop, run):
    """The constants that the tool knows at the head of the loop when the
    machine comes there for the first time, through `run`, for the second
    time, and so on: up to `MOST` rounds, or until a round knows what the
    round before it knew, after which no round can be told from the next."""
    head, body = loop["head"], loop["body"]
    rounds = [constants(values(f, run[0], set(run) | {head})[head]) if run else {}]
    while len(rounds) < MOST:
        at = values(f, head, body, {(back, head) for back in loop["round"]}, rounds[-1])
        ends = [constants(at[back]) for back in loop["round"] if back in at]
        known = {r: c for r, c in ends[0].items() if all(end.get(r) == c for end in ends)} if ends else {}
        if known == rounds[-1]:
            break
        rounds.append(known)
    return rounds


def areas(f, region, known):
    """The bytes that the stores of `region` can go to: for every register
    of the state at the start that a store goes through, from the first
    byte to the last of all the stores through it. `None` if the tool
    cannot say of a store through what it goes."""
    span = {}
    for a in sorted(region):
        if f.at[a][0] not in outline.STORE or a not in known:
            continue
        place = PLACE.fullmatch(f.at[a][1])
        held = known[a][place.group(2)] if place else None
        if held is None:
            return None
        for root, c in held:
            first = c + int(place.group(1))
            low, high = span.get(root, (first, first))
            span[root] = (min(low, first), max(high, first + WIDTH[f.at[a][0]]))
    return [(word((root, low)), str(high - low)) for root, (low, high) in sorted(span.items())]


def state(registers, areas):
    """The state that is left, but for where it is: `t` with the bytes of
    these areas rewritten and these registers written."""
    text = "t"
    for i, (base, size) in enumerate(areas):
        text = f"({text}.patch ({base}) ({size}) f{i})"
    for r in registers:
        text = f"({text}.set {r}#5 j{r})"
    return text


def post(registers, leaves, areas):
    """What a theorem says of the state `u` that is reached."""
    names = [f"f{i}" for i in range(len(areas))] + [f"j{r}" for r in registers]
    if len(leaves) == 1:
        said = f"u = {state(registers, areas)}.jump 0x{leaves[0]:08x}#32"
    else:
        names.append("p")
        places = " ∨ ".join(f"p = 0x{a:08x}#32" for a in leaves)
        said = f"u = {state(registers, areas)}.jump p ∧ ({places})"
    return (f"∃ {' '.join(names)}, " if names else "") + said


def close(registers, leaves, areas):
    """The end of every way: the state that was reached is the one stated."""
    listed = ", ".join(f"{r}#5" for r in registers)
    proof = f"by only_wrote ([{listed}] : List Reg)"
    if areas:
        proof += " in [" + ", ".join(f"({base}, {size})" for base, size in areas) + "]"
    blanks = ["_"] * (len(areas) + len(registers))
    if len(leaves) > 1:
        # Which of the places it is: the first that holds by definition.
        ways = [f"exact {'Or.inr (' * i}{'Or.inl rfl' if i < len(leaves) - 1 else 'rfl'}{')' * i}"
                for i in range(len(leaves))]
        return f"exact ⟨{', '.join(blanks + ['_', proof, 'by first | ' + ' | '.join(ways)])}⟩"
    return f"exact ⟨{', '.join(blanks + [proof])}⟩" if blanks else f"exact ({proof})"


def took(registers, leaves, areas):
    """What a theorem gave, taken apart: the names of `post`, and a way for
    each place that it can have come to."""
    names = [f"f{i}" for i in range(len(areas))] + [f"j{r}" for r in registers]
    if len(leaves) > 1:
        return f"rintro u ⟨{', '.join(names + ['p', 'rfl', '(' + ' | '.join(['rfl'] * len(leaves)) + ')'])}⟩"
    return f"rintro u ⟨{', '.join(names + ['rfl'])}⟩" if names else "rintro u rfl"


def always(f, loop):
    """A register that the loop writes on every way through it: before
    every place from which it leaves."""
    for register, places in sorted(loop["writes"].items()):
        if any(all(place in f.dom[leave] for leave in loop["exits"]) for place in places):
            return register
    return None


# How many rounds the bytes are of, in the statement, in its first case and in
# its second: as they are, and in the wrong statement that is a round short.
ROUNDS = {False: ("(k + 1)", "(0 + 1)", "(k + 1 + 1)"), True: ("k", "0", "(k + 1)")}


def guards(f, inner, region, known):
    """What the branches say that lead to the loop `inner`, of the registers
    at the start: for every `beq` or `bne` that every way to the loop
    passes and that only one way out of leads there, and whose two
    registers the tool can say, the condition as Lean has it among the
    facts of a walk."""
    said = []
    for b in sorted(region & f.dom[inner["head"]]):
        op, args = f.at[b]
        if op not in ("beq", "bne", "beqz", "bnez") or b in inner["body"] or b not in known:
            continue
        fields = args.split(",")
        pair = [fields[0], fields[1] if op in ("beq", "bne") else "zero"]
        held = [known[b][r] for r in pair]
        if any(v is None or len(v) != 1 for v in held) or all(next(iter(v))[0] == "zero" for v in held):
            continue
        on = [n for n in f.succ[b] if n in f.dom[inner["head"]]]
        if len(on) != 1 or len(f.succ[b]) != 2:
            continue
        jumped = on[0] == outline.target(args)
        equal = f"{word(next(iter(held[0])))} = {word(next(iter(held[1])))}"
        said.append(equal if jumped == (op in ("beq", "beqz")) else f"¬{equal}")
    return said


def passing(f, loop, start, region, proven, cut, loose):
    """How a walk from `start` passes the loops inside `loop`: where it
    stops, by what it goes on from each stop, and for each loop inside
    that counts what the theorem assumes of it, with the names of the
    count and of the assumption. What a loop inside counts from and up to
    is said of the registers at `start`, as they are there when the
    machine comes to it without the ways in `cut`. `None` if a loop inside
    has no theorem that a walk can pass by, or the tool cannot say that;
    with `loose`, the assumptions say nothing, and there must be one."""
    stops, passes, assumed = [], [], []
    for h in loop["inside"]:
        inner, theorem = f.loops[h], proven.get(h)
        if not theorem or not theorem["plain"]:
            return None
        use = f"loop_{h:x} _ (by is_loaded) (by tidy)"
        if theorem["form"] == "counted":
            moved, fixed, step = theorem["counter"]
            known = values(f, start, region, cut | {(back, h) for back in inner["round"]})
            held = [known.get(h, {}).get(r) for r in (moved, fixed)]
            if any(v is None or len(v) != 1 for v in held):
                return None
            steps = f"Steps ({word(next(iter(held[0])))}) ({word(next(iter(held[1])))}) {step} (k{h:x} + 1)"
            needs = guards(f, inner, region, known)
            assumed.append((f"k{h:x}", f"hs{h:x}", " → ".join(needs + ["True" if loose else steps])))
            given = f"hs{h:x}" + " (by assumption)" * len(needs)
            use = (f"loop_{h:x} k{h:x} _ (by is_loaded) (by tidy)"
                   f" (by first | (tidy; done) | (tidy; exact {given}))")
        stops.append(theorem["at"])
        passes.append((theorem["at"], use, took(theorem["registers"], inner["leaves"], [])))
    return None if loose and not assumed else (stops, passes, assumed)


def walked(stops, passes, pad):
    """The walk to one of `stops` on every way, past the loops inside."""
    halt = ", ".join(f"0x{a:08x}#32" for a in stops)
    text = f"{pad}walk_all {halt}\n"
    if passes:
        text += f"{pad}iterate 8 (\n" + "".join(
            f"{pad}  ways_at 0x{a:08x}#32 => (\n{pad}    refine Leads.then ({use}) ?_\n{pad}    {taken}\n"
            f"{pad}    walk_all {halt})\n" for a, use, taken in passes).rstrip("\n") + ")\n"
    return text


def counted(f, loop, proven, without=None, short=False, loose=False):
    """The theorem by induction over the rounds, if the loop counts; as a
    wrong statement, with the register `without` left out, with the
    bytes of one round left out (`short`), or with nothing assumed of what
    the loops inside count (`loose`)."""
    found = counter(f, loop)
    store = through(f, loop) if loop["stores"] else None
    head, leaves = loop["head"], loop["leaves"]
    inside = found and passing(f, loop, head, loop["body"], proven, {(back, head) for back in loop["round"]}, loose)
    if not found or not inside or (loop["stores"] and not store):
        return None
    stops, passes, assumed = inside
    # What is assumed of a loop inside has to hold in every round: of registers that the loop leaves alone.
    if any(REG[int(r)] in loop["writes"] for _, _, said in assumed for r in re.findall(r"t\.get (\d+)#5", said)):
        return None
    moved, fixed, step = found
    registers = sorted(REG.index(r) for r in loop["writes"] if r != without)
    said, apart, code, rest = f"`{moved}` goes by {step} up to `{fixed}`", "", "", ""
    area = lambda rounds: []
    if store:
        base, width = store
        pointer = f"t.get {REG.index(base)}#5"
        area = lambda rounds: [(pointer, f"{width} * {ROUNDS[short][rounds]}")]
        said += f"; it stores through `{base}`, which goes by {width}"
        apart = f"\n    Apart entry code.size ({pointer}) ({width} * (k + 1)) →"
        code, rest = " hcode", " (by tidy; exact hcode.rest)"
    counts = "".join(f" ({count} : Nat)" for count, _, _ in assumed)
    needs = "".join(f"\n    ({what}) →" for _, _, what in assumed)
    names = "".join(f" {name}" for _, name, _ in assumed)
    # The same of the state after a round: it holds by definition, the registers being others.
    again = "".join(f" {name}" for _, name, _ in assumed)
    walk = walked([leaves[0], head] + stops, passes, "    ")
    text = f"""/-- The loop at 0x{head:x}, {len(loop["body"])} instructions: {said}. -/
theorem loop_{head:x} (k : Nat){counts} : ∀ t : State, Loaded t.mem entry code → t.pc = 0x{head:08x}#32 →
    Steps (t.get {REG.index(moved)}#5) (t.get {REG.index(fixed)}#5) {step} (k + 1) →{apart}{needs}
    Leads t fun u => {post(registers, leaves, area(0))} := by
  induction k with
  | zero =>
    intro t hload hpc h{code}{names}
    have arrives := h.last
    have arrives' := h.last'
    mstep
{walk}    all_goals (arrive; {close(registers, leaves, area(1))})
  | succ k ih =>
    intro t hload hpc h{code}{names}
    have goes := h.more (by decide)
    have goes' := h.more' (by decide)
    mstep
{walk}    all_goals (
      refine Leads.then (ih _ (by is_loaded) (by tidy) (by tidy; exact h.next){rest}{again}) ?_
      {took(registers, leaves, area(0))}
      arrive
      {close(registers, leaves, area(2))})
"""
    return {"form": "counted", "text": text, "at": head, "registers": registers, "stores": bool(store),
            "plain": not store and not loop["inside"], "counter": found}


def unrolled(f, loop, run, proven, without=None, short=False, fewer=False, loose=False):
    """The theorem by a walk that begins with the straight code `run`
    before the loop, and passes the loops inside by their theorems in
    `proven`; as a wrong statement, with the register `without` left out,
    with the last byte of the first area left out (`short`), with the
    last place to leave to left out (`fewer`), or with nothing assumed of
    what the loops inside count (`loose`)."""
    head, leaves = loop["head"], loop["leaves"]
    start = run[0] if run else head
    region = set(run) | loop["body"]
    places = areas(f, region, values(f, start, region))
    inside = passing(f, loop, start, region, proven, set(), loose)
    if places is None or not inside or (short and not places) or (fewer and len(leaves) == 1):
        return None
    stops, passes, assumed = inside
    hypotheses = [f" (hcode{i} : Apart entry code.size ({base}) {size})" for i, (base, size) in enumerate(places)]
    hypotheses += [f" ({count} : Nat) ({name} : {what})" for count, name, what in assumed]
    if short:
        places[0] = (places[0][0], str(int(places[0][1]) - 1))
    written = set(loop["writes"]) | {r for a in run if (r := outline.written(*f.at[a]))}
    registers = sorted(REG.index(r) for r in written - {without})
    where = f"from 0x{start:x}, where the straight code before it begins" if run else "from its head"
    stated = leaves[:-1] if fewer else leaves
    text = f"""/-- The loop at 0x{head:x}, {len(loop["body"])} instructions, {where}. -/
theorem loop_{head:x} (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x{start:08x}#32){"".join(hypotheses)} :
    Leads t fun u => {post(registers, stated, places)} := by
{walked(leaves + stops, passes, "  ")}  all_goals (arrive; {close(registers, stated, places)})
"""
    return {"form": "unrolled", "text": text, "at": start, "registers": registers, "stores": bool(places),
            "plain": not places and len(leaves) == 1 and not loop["inside"], "run": run}


def rounds(f, loop, run, count, without=None, short=False, fewer=False):
    """The theorem by `count` theorems more, one for each round: each
    walks one round from the head, assumes the constants that the tool
    knows there in that round, and where it comes to the head again it
    goes on by the theorem of the next round. The theorem itself walks
    `run` and goes on by the first of them. Wrong statements as for
    `unrolled`."""
    head, leaves, body = loop["head"], loop["leaves"], loop["body"]
    known = round_by_round(f, loop, run)
    start = run[0] if run else head
    region = set(run) | body
    places = areas(f, region, values(f, start, region))
    if (loop["inside"] or len(known) < count or places is None or (short and not places)
            or (fewer and len(leaves) == 1)):
        return None
    apart = lambda places: "".join(
        f" (hcode{i} : Apart entry code.size ({base}) {size})" for i, (base, size) in enumerate(places))
    registers = sorted(REG.index(r) for r in loop["writes"])
    halt = ", ".join(f"0x{a:08x}#32" for a in leaves + [head])
    text, on, use = "", "", ""
    for number in range(count, 0, -1):
        given = sorted((REG.index(r), c % 2 ** 32) for r, c in known[number - 1].items())
        within = areas(f, body, values(f, head, body, given=known[number - 1]))
        if within is None:
            return None
        assumed = "".join(f" (h{r} : t.get {r}#5 = {c}#32)" for r, c in given)
        text += f"""/-- The loop at 0x{head:x}, from the {number}. time that the machine is at its head. -/
theorem loop_{head:x}_round_{number} (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x{head:08x}#32){assumed}{apart(within)} :
    Leads t fun u => {post(registers, leaves, within)} := by
  mstep
  walk_all {halt}
{on}  all_goals (arrive; {close(registers, leaves, within)})

"""
        use = (f"  refine Leads.then (loop_{head:x}_round_{number} _ (by is_loaded) (by tidy){' (by tidy)' * len(given)}"
               + " (by first | (tidy; done) | (tidy; first | assumption | apart_base))" * len(within)
               + f") ?_\n  {took(registers, leaves, within)}\n")
        on = f"  ways_at 0x{head:08x}#32 => (\n  {use.rstrip().replace(chr(10), chr(10) + '  ')})\n"
    hypotheses = apart(places)
    if short:
        places[0] = (places[0][0], str(int(places[0][1]) - 1))
    written = set(loop["writes"]) | {r for a in run if (r := outline.written(*f.at[a]))}
    all_registers = sorted(REG.index(r) for r in written - {without})
    where = f"from 0x{start:x}, where the straight code before it begins" if run else "from its head"
    stated = leaves[:-1] if fewer else leaves
    text += f"""/-- The loop at 0x{head:x}, {len(body)} instructions, {where}: {count} rounds. -/
theorem loop_{head:x} (t : State) (hload : Loaded t.mem entry code) (hpc : t.pc = 0x{start:08x}#32){hypotheses} :
    Leads t fun u => {post(all_registers, stated, places)} := by
  walk_to 0x{head:08x}#32
{use}  all_goals (arrive; {close(all_registers, stated, places)})
"""
    return {"form": "rounds", "text": text, "at": start, "registers": all_registers, "stores": bool(places),
            "plain": not places and len(leaves) == 1, "run": run, "count": count}


def forms(f, loop, proven):
    """The theorems to try for a loop, in their order."""
    tries = [counted(f, loop, proven)] if len(loop["leaves"]) == 1 else []
    runs = []
    for run in (before(f, loop, False), before(f, loop, True), []):
        if run not in runs:
            runs.append(run)
            tries.append(unrolled(f, loop, run, proven))
    for run in runs:
        tries += [rounds(f, loop, run, count) for count in range(2, MOST + 1)]
    return [t for t in tries if t]


def wrong(f, loop, theorem, proven):
    """The wrong statements in the form of a theorem that Lean accepted."""
    without = always(f, loop)
    if theorem["form"] == "counted":
        tries = [without and counted(f, loop, proven, without), theorem["stores"] and counted(f, loop, proven, short=True),
                 counted(f, loop, proven, loose=True)]
    else:
        form = (lambda **how: unrolled(f, loop, theorem["run"], proven, **how)) if theorem["form"] == "unrolled" \
            else (lambda **how: rounds(f, loop, theorem["run"], theorem["count"], **how))
        tries = [without and form(without=without), form(short=True), form(fewer=True),
                 theorem["form"] == "unrolled" and form(loose=True)]
    return [t for t in tries if t]


def main():
    program, symbol, Name = sys.argv[1:4]
    f = Function(program, symbol)
    head_of_file = f"""import MC.Image.{Name}

/-! Generated by `tools/loops.py`: the loops of `{symbol}` for which the
tool has a form of theorem that Lean accepts. Each theorem says that the
machine comes from the loop to a place after it, with the memory as it was
and with every register as it was, but for the registers that the loop
writes and the bytes that it can store to; what those hold is not said.
Statements and proofs are the tool's. -/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 4000
-- A walk round a loop is long, and one that does not end is ended by the tool.
set_option maxHeartbeats 4000000

open MC MC.Image.{Name}

namespace MC.Proof.{Name}Loops

"""
    proven, tried = {}, {}

    def accepted(loop, text):
        """Whether Lean accepts a theorem about a loop, in a file of its
        own with the theorems of the loops inside it."""
        module = f"MC/Proof/{Name}Loop{loop['head']:x}"
        inside = "\n".join(proven[h]["text"] for h in loop["inside"] if h in proven)
        trial = Trial(module, f"{head_of_file}{inside}\n{text}\nend MC.Proof.{Name}Loops\n")
        return trial.passes(module, SECONDS)

    def verdict(loop):
        """The first theorem that Lean accepts for a loop, if any, and
        whether it also accepts each wrong statement in that form."""
        tried[loop["head"]] = forms(f, loop, proven)
        for theorem in tried[loop["head"]]:
            if accepted(loop, theorem["text"]):
                return theorem, [accepted(loop, w["text"]) for w in wrong(f, loop, theorem, proven)]
        return None

    for loop in f.loops.values():
        loop["why"] = why_not(f, loop)
    # The loops inside before the loops around them.
    for depth in sorted({f.depth(loop) for loop in f.loops.values()}):
        level = [loop for loop in f.loops.values() if not loop["why"] and f.depth(loop) == depth]
        for loop, found in zip(level, each(level, verdict)):
            if found:
                proven[loop["head"]] = {**found[0], "wrong": found[1]}

    print(f"{f.name}: {len(f.code)} instructions, {len(f.loops)} loops")
    for head, loop in f.loops.items():
        if head in proven:
            theorem = proven[head]
            said = f"proven, {theorem['form']}" + (f" ({theorem['count']})" if "count" in theorem else "")
            said += ", it stores" * theorem["stores"]
            said += f", to {len(loop['leaves'])} places" * (len(loop["leaves"]) > 1)
            said += ", with a loop inside" * bool(loop["inside"])
        elif loop["why"]:
            said = "nothing stated: " + loop["why"]
        elif not tried[head]:
            said = "nothing stated: the tool has no form for it"
            if any(h not in proven or not proven[h]["plain"] for h in loop["inside"]):
                said += ", a loop inside it has no theorem that a walk can pass by"
            elif loop["stores"]:
                said += ", it cannot say where a store goes"
        else:
            said = "nothing stated: Lean accepted no proof (" + ", ".join(
                f"{t['form']}{' ' + str(t['count']) if 'count' in t else ''} from 0x{t['at']:x}"
                for t in tried[head]) + ")"
        print(f"  0x{head:x}, {len(loop['body'])} instructions: {said}")
    kinds = [t["form"] for t in proven.values()]
    print(f"{len(proven)} of {len(f.loops)} loops have a theorem: "
          f"{kinds.count('counted')} counted, {kinds.count('unrolled')} unrolled, {kinds.count('rounds')} by rounds")
    refused = [passed for t in proven.values() for passed in t["wrong"]]
    none = sum(not t["wrong"] for t in proven.values())
    print(f"{refused.count(False)} wrong statements, each a register, some bytes, a place or an assumption short, rejected; "
          f"{refused.count(True)} accepted; {none} loops without one")

    order = sorted(proven, key=lambda head: (f.depth(f.loops[head]), head))
    text = head_of_file + "\n".join(proven[head]["text"] for head in order)
    text += "\n" + "".join(f"#print axioms loop_{head:x}\n" for head in order)
    module = f"MC/Proof/{Name}Loops"
    (HERE / f"lean/{module}.lean").write_text(text + f"\nend MC.Proof.{Name}Loops\n")
    # The file as a whole, and what its theorems rest on.
    run = subprocess.run([HERE / "check.sh", module], capture_output=True, text=True)
    said = run.stdout + run.stderr
    rest_on = set(re.findall(r"depends on axioms: \[([^\]]*)\]", said.replace("\n", " ")))
    print(f"the file is {'accepted' if run.returncode == 0 and 'error' not in said else 'REFUSED'};"
          f" its theorems rest on: {'; '.join(sorted(rest_on))}")
    sys.exit(run.returncode != 0 or "error" in said or True in refused)


if __name__ == "__main__":
    main()
