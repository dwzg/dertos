#!/usr/bin/env python3
"""Finds, for the loops of a kernel's entry, the proofs that they compute
what the model's loops compute, by trying every way to place the model's
values.

    find.py <Image> <program> <table.json> [loop ...]

`<Image>` names the Lean data of `dertos_trap` of `<program>`
(`image.py`), and `table.json` is what `hints.py` writes for it. For a
loop of the proven core the tool puts a description together:

- the model's loop, its values and the fields that it reads of an entry:
  from the file that Aeneas made, by the name of the function that the
  debug information gives for the loop;
- where the loop begins and leaves, how it goes round (a register that
  moves through the entries up to another register, or two rounds
  unrolled around a register that is zero in the first), the registers
  that it carries and those that it only reads, and the numbers that the
  code before the loop puts into such a register: from the instructions;
- the size of an entry, the places of its fields and, for a field with
  cases, which number in memory is which case and where each case keeps
  what it carries: from the debug information; and from what the loop
  loads, where the register points inside an entry.

What is left open is which carried registers hold the model's value and
which one moves, and which registers hold the values that the model only
reads. A value takes one register, two for a number of 64 bits or for a
number that is there or not, three for a number of 64 bits that is there
or not. A value that the model only reads and that is there or not may
also be in no register: then the code is made for the case that it is
not there. Every way is written out as a Lean
file from one template, with one proof script for all, and Lean says
which one holds. The file that passes is kept as
`lean/MC/Find/<Image>/<Name>.lean`. A loop that is not of the template's
shape is listed with the reason.

Nothing in a description is believed: a wrong place, offset, case number
or form makes a statement that Lean refuses, or one that nothing after it
can use.
"""

import itertools
import json
import pathlib
import re
import sys

sys.path.insert(0, str(pathlib.Path(__file__).parent))
import carried
import hints
import outline
import trial

HERE = pathlib.Path(__file__).resolve().parent.parent
REG = ("zero ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 "
       "s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6").split()

# How a value of the model is in a word `w`.
FORM = {
    "number": lambda w, v: f"({w}).toNat = {v}.val",
    "bits": lambda w, v: f"{w} = {v}.bv",
    "flag": lambda w, v: f"{w} = if {v} then 1#32 else 0#32",
}


def held(form, registers, v):
    """A value of the model in registers."""
    if form == "wide":
        low, high = registers
        return f"wide (s.get {r(low)}) (s.get {r(high)}) = {v}.val"
    if form == "maybe":
        return "Kept " + " ".join(f"(s.get {r(reg)})" for reg in registers) + f" {v}"
    return FORM[form](f"s.get {r(registers[0])}", v)


# A value that is there or not, in three registers: whether, and the two
# words of it.
KEPT = {"Option U64": """/-- A time that is there or not, in three words. -/
def Kept (there low high : Word) : Option U64 → Prop
  | .none => there = 0#32
  | .some x => there = 1#32 ∧ wide low high = x.val
""", "Option Usize": """/-- A number that is there or not, in two words. -/
def Kept (there word : Word) : Option Usize → Prop
  | .none => there = 0#32
  | .some x => there = 1#32 ∧ word = BitVec.ofNat 32 x.val
"""}


def place(offset):
    return "p" if offset == 0 else f"p + {offset % 2**32}#32"


class Layout:
    """How values of the model's types lie in memory, from the debug
    information: as Lean text about the words `w` from the address `p`."""

    def __init__(self, dies, model):
        self.dies, self.model, self.words, self.count = dies, model, set(), 0

    def of(self, die):
        m = re.match(r"0x([0-9a-f]+)", die.attrs.get("DW_AT_type", ""))
        return self.dies.get(int(m.group(1), 16)) if m else None

    def cases(self, kind):
        """The cases of a type of the model that has cases, each with the
        types of what it carries."""
        if kind.startswith("Option "):
            return [("none", []), ("some", [kind.removeprefix("Option ").strip("()")])]
        m = re.search(rf"^inductive {re.escape(kind)} where\n((?:\|.*\n)+)", self.model, re.M)
        if not m:
            return None
        return [(name, [t.strip() for t in rest.split("→")[:-1]])
                for name, rest in re.findall(r"^\| (\w+) : (.+)$", m.group(1), re.M)]

    def scalar(self, kind, base, v):
        self.words.add(base)
        if kind == "Std.Usize":
            return [f"(w ({place(base)})).toNat = {v}.val"]
        if kind == "Std.U32":
            return [f"w ({place(base)}) = {v}.bv"]
        if kind == "Std.U8":
            self.words.add(base)
            return [f"(b ({place(base)})).toNat = {v}.val"]
        if kind == "Std.U64":
            self.words.add(base + 4)
            return [f"wide (w ({place(base)})) (w ({place(base + 4)})) = {v}.val"]
        return None

    def arms(self, die, kind, base):
        """Every form of a value of the type, as a pattern for a definition,
        a pattern for `rcases`, and what the words are for it."""
        if kind in ("Std.Usize", "Std.U32", "Std.U64", "Std.U8"):
            self.count += 1
            v = f"x{self.count}"
            return [(v, v, self.scalar(kind, base, v))]
        cases = self.cases(kind)
        part = next((c for c in die.children if c.tag == "DW_TAG_variant_part"), None) if die else None
        if not cases or not part:
            return None
        told = next(c for c in part.children if c.tag == "DW_TAG_member")
        at = base + int(told.attrs["DW_AT_data_member_location"], 16)
        two = (self.of(told).name() == "u64")
        variants = {}
        for variant in (c for c in part.children if c.tag == "DW_TAG_variant"):
            member = next(c for c in variant.children if c.tag == "DW_TAG_member")
            variants[member.name().lower()] = (variant.attrs.get("DW_AT_discr_value"), member)
        found, shapes = [], []
        for name, carried_ in cases:
            if name.lower() not in variants:
                return None
            number, member = variants[name.lower()]
            inside = self.of(member)
            start = base + int(member.attrs["DW_AT_data_member_location"], 16)
            said = []
            if number is not None:
                self.words.add(at)
                said.append(f"w ({place(at)}) = {int(number, 16)}#32")
                if two:
                    self.words.add(at + 4)
                    said.append(f"w ({place(at + 4)}) = 0#32")
            elif len(carried_) != 1 or self.cases(carried_[0]) is None:
                # A case without a number of its own is told by what it carries.
                return None
            parts = [[("", "", [])]]
            for k, inner in enumerate(carried_):
                field = next((c for c in inside.children if c.tag == "DW_TAG_member" and c.name() == f"__{k}"), None)
                if field is None:
                    return None
                sub = self.arms(self.of(field), inner, start + int(field.attrs["DW_AT_data_member_location"], 16))
                if sub is None:
                    return None
                parts.append(sub)
            for combination in itertools.product(*parts):
                definition = " ".join(f"({d})" if " " in d else d for d, _, _ in combination if d)
                found.append((f".{name} {definition}".strip(), None, said + [c for _, _, cs in combination for c in cs]))
            # For `rcases`: what the case carries, each with its own cases.
            taken = [f"({sub[0][1]})" if "|" in sub[0][1] else sub[0][1] for sub in parts[1:]]
            shapes.append("_" if not taken else taken[0] if len(taken) == 1 else "⟨" + ", ".join(taken) + "⟩")
        return [(d, " | ".join(shapes), cs) for d, _, cs in found]




# The file that Aeneas made of the proven core.
MODEL = HERE.parent.parent / "proofs/DeRTOS/Extracted/DertosCore.lean"
# How many registers hold a value of a type of the model, and how.
HELD = {"Std.Usize": ("number", 1), "Std.U32": ("bits", 1), "Bool": ("flag", 1), "Std.U64": ("wide", 2),
        "Option Std.U64": ("maybe", 3), "Option Std.Usize": ("maybe", 2)}
# A value that the model only reads and that is there or not: the code is
# made for one of the two, so no register says which.
CASE = {"Option Std.Usize": ("number", 1), "Option Std.U64": ("wide", 2)}
MOST = 200


def bare(name):
    return name.strip("«»")


def record(model, name):
    """The fields of a structure of the model, with their types."""
    m = re.search(rf"^structure {re.escape(name)} where\n((?:  .*\n)+)", model, re.M)
    return dict(re.findall(r"^  (\S+) : (.+)$", m.group(1), re.M)) if m else None


def layout(dies, name, fields):
    """Size and places of the fields of the structure `name` that has
    them all, from the debug information."""
    for die in dies.values():
        if die.tag != "DW_TAG_structure_type" or die.name() != name:
            continue
        places = {c.name(): int(c.attrs["DW_AT_data_member_location"], 16) for c in die.children
                  if c.tag == "DW_TAG_member" and "DW_AT_data_member_location" in c.attrs}
        if all(bare(f) in places for f in fields) and "DW_AT_byte_size" in die.attrs:
            return int(die.attrs["DW_AT_byte_size"], 16), {f: places[bare(f)] for f in fields}
    return None


def describe(program, symbol, rows):
    """For every loop of the core in the function: its description, or
    why it is not of the shape that the template is for."""
    model = re.sub(r"\(Option\n +", "(Option ", MODEL.read_text())
    _, code = outline.function(program, symbol)
    succ = outline.flow(code)
    loops = outline.loops(code[0][0], succ)
    before, uses = carried.live(code, succ)
    at = {a: (op, args) for a, op, args in code}
    after = {a: b for (a, _, _), (b, _, _) in zip(code, code[1:])}
    dies = None
    found, names = {}, {}
    for row in rows:
        if row["kind"] != "core":
            continue
        head, loop = row["head"], loops[row["head"]]
        body = sorted(loop["body"])
        path = row["function"].removeprefix("dertos_core::").replace("::", ".") + "_loop"
        short = path.split(".")[-1].removesuffix("_loop").capitalize()
        names[short] = names.get(short, 0) + 1
        name = short + ("" if names[short] == 1 else str(names[short]))

        def no(why):
            found[name] = (head, row["source"], why)

        whole_ = re.search(rf"^def {re.escape(path)}\.body\n((?:.*\n)+?)  := do\n((?:.*\n)+?)\n", model, re.M)
        m = whole_ and re.fullmatch(r"(.*) : Result \(ControlFlow \((.+) × Std\.Usize\) (.+)\)", " ".join(whole_.group(1).split()))
        if not m:
            no("the model has no loop of this function with values and a counter")
            continue
        inner = whole_.group(2)
        kinds = [k.strip("()") for k in m.group(2).split(" × ")]
        arguments = re.findall(r"\((\S+) : ([^()]+)\)", m.group(1))
        slices = [(v, ty.removeprefix("Slice ")) for v, ty in arguments if ty.startswith("Slice ")]
        if len(slices) != 1 or arguments[0][0] != slices[0][0] or arguments[-1] != ("i", "Std.Usize") or len(arguments) < 2 + len(kinds):
            no("the model's loop is not over one slice with a counter")
            continue
        (slice_, element), values, reads = slices[0], arguments[-1 - len(kinds):-1], arguments[1:-1 - len(kinds)]
        value, kind = values[0]
        # A value that is a record that is there or not: a register says
        # whether, and a field of it is in a register, is equal to a value
        # that the model only reads, or is not kept.
        fields_of = record(model, kind.removeprefix("Option ")) if kind.startswith("Option ") and HELD.get(kind, ("record",))[0] == "record" else None
        if fields_of and all(ty in ("Std.Usize", "Std.U32") for ty in fields_of.values()):
            HELD[kind] = ("record", 1 + len(fields_of))
        if ([ty for _, ty in values] != kinds or [k.strip("()") for k in m.group(3).strip("()").split(" × ")] != kinds
                or any(k not in HELD for k in kinds) or (len(kinds) > 1 and any(HELD[k][0] in ("maybe", "record") for k in kinds))
                or any(ty not in HELD and ty not in CASE for _, ty in reads)):
            no("a value of the model is of a type without a form in a word")
            continue
        # The machine: one way round, by a `bne` of a register that one
        # `addi` moves and one that the loop does not write.
        writes = {}
        for a in body:
            for reg in uses[a][1]:
                writes.setdefault(reg, []).append(a)
        if any(carried.call(*at[a]) or at[a][0] in outline.STORE for a in body):
            no("the loop calls or stores")
            continue
        op, args = at[loop["round"][0]]
        pair = args.split(",")[:2]
        moving = [(x, y) for x, y in (pair, pair[::-1]) if y not in writes and len(writes.get(x, [])) == 1
                  and at[writes[x][0]][0] == "addi" and at[writes[x][0]][1].split(",")[-2] == x]
        twice = None
        if len(loop["round"]) == 1 and op == "beqz":
            # Two rounds, unrolled around a register that is zero in the
            # first: the last bit of it is asked at the end, after it is
            # set to one, and the entry's address is replaced by that of
            # the second entry, which another register holds.
            asked = args.split(",")[0]
            tail = []
            for a in reversed([a for a in body if a < loop["round"][0]]):
                if len(succ[a]) != 1 or at[a][0] in ("j", "jal", "jalr"):
                    break
                tail.insert(0, a)
                if any(a in succ[b] for b in body if after.get(b) != a):
                    break
            last = {reg: a for a in tail for reg in uses[a][1]}
            test = at[last[asked]] if asked in last else ("", "")
            turn = test[1].split(",")[1] if test[0] == "andi" and test[1].split(",")[2:] == ["1"] else None
            based = {g.group(1) for a in body if at[a][0] == "lw" and (g := re.search(r"\((\w+)\)$", at[a][1]))} - {"sp"}
            base = next(iter(based)) if len(based) == 1 else None
            move = at[last[base]] if base in last else ("", "")
            if (turn and [at[a] for a in writes[turn]] == [("li", f"{turn},1")] and last.get(turn, 0) > last[asked]
                    and move[0] == "mv" and move[1].split(",")[1] not in writes):
                ones = sorted(reg for reg in before[head] if reg in last and at[last[reg]] == ("li", f"{reg},1"))
                twice = (turn, move[1].split(",")[1], [reg for reg in ones if reg != turn])
                moved, end = base, None
        if twice is None and (len(loop["round"]) != 1 or op != "bne" or len(moving) != 1):
            no("the loop does not go round by one register that moves to an end")
            continue
        count = None
        if twice is None and at[writes[moving[0][0]][0]][1].split(",")[-1] in ("1", "0x1"):
            # A register that counts the rounds up to one that holds how
            # many there are; the entries, if the loop loads any, through
            # one more register that one `addi` moves.
            count, end = tuple(moving[0]), None
            bases = {g.group(1) for a in body if at[a][0] in ("lw", "lbu") and (g := re.search(r"\((\w+)\)$", at[a][1]))}
            # The loop may load through a copy of the register that moves.
            copies = {b: at[a][1].split(",")[1] for b in bases for a in writes.get(b, []) if at[a][0] == "mv"}
            bases = {copies.get(b, b) for b in bases}
            if len(bases) > 1 or any(len(writes.get(b, [])) != 1 or at[writes[b][0]][0] != "addi"
                                     or at[writes[b][0]][1].split(",")[-2] != b for b in bases):
                no("the loop does not load through one register that moves")
                continue
            moved = bases.pop() if bases else None
            stride = int(at[writes[moved][0]][1].split(",")[-1], 0) if moved else 0
        elif twice is None:
            (moved, end), = moving
            stride = int(at[writes[moved][0]][1].split(",")[-1], 0)
        # An entry: the fields that the model reads of it, where the
        # debug information puts them, and from where the loop loads.
        variable = re.search(rf"let (\S+) ← Slice\.index_usize {re.escape(slice_)} i\n", inner)
        fields = sorted(set(re.findall(rf"\b{re.escape(variable.group(1))}\.(«?\w+»?)", inner))) if variable else []
        types = {bare(f): ty for f, ty in (record(model, element) or {}).items()}
        named = list(fields)
        if variable and re.search(rf"\bok {re.escape(variable.group(1))}\n", inner):
            # The model takes the entry as a whole: all of its fields.
            fields = sorted(record(model, element) or {})
        dies = dies or hints.dies(program)
        if moved is None:
            fields = []
        laid = layout(dies, element.split(".")[-1], fields) if fields and all(bare(f) in types for f in fields) else None
        if laid and twice:
            stride = laid[0]
        if moved is not None and (not laid or laid[0] != stride):
            no("the entries are not of the size by which the register moves")
            continue
        # How each field lies in memory, from the first byte of an entry.
        lay = Layout(dies, model)
        members = {c.name(): c for die in dies.values() if die.tag == "DW_TAG_structure_type"
                   and die.name() == element.split(".")[-1] for c in die.children if c.tag == "DW_TAG_member"}
        entry, first = [], set()
        for f in fields:
            arms = lay.arms(lay.of(members[bare(f)]), types[bare(f)], laid[1][f])
            if arms is None:
                entry = None
                break
            if f in named:
                first.add(laid[1][f])
            entry.append((f, types[bare(f)], laid[1][f], arms))
        if entry is None or (moved is not None and not entry) or sum(len(arms) > 1 for _, _, _, arms in entry) > 1:
            no("the model reads a field of a type without a form in memory")
            continue
        # Where the moving register points inside an entry: every word
        # that the loop loads is a word of a field, and the first word of
        # every field is loaded.
        through = [moved] + ([b for b, c in copies.items() if c == moved] if count else [])
        loads = {int(g.group(1), 0) for a in body if at[a][0] in ("lw", "lbu") and (g := re.search(rf",(-?\w+)\(({'|'.join(map(str, through))})\)", at[a][1]))}
        shifts = [0] if moved is None else [d for d in range(stride) if loads <= {w - d for w in lay.words} and {w - d for w in first} <= loads]
        if len(shifts) != 1:
            no("what the loop loads is not the fields that the model reads")
            continue
        # The functions of the model that the loop calls, to look into.
        called = sorted(set(re.findall(r"← ((?:\w+\.)+\w+) ", inner)) - {"Slice.index_usize"})
        # Which carried register holds the value and which one moves is
        # for Lean to say, and which of the registers that the loop only
        # reads holds which of the values that the model only reads.
        kept = sorted(reg for reg in before[head] if reg in writes and not (twice and reg in (twice[0], moved, *twice[2]))
                      and not (count and reg in (count[0], moved)))
        inputs = sorted({reg for a in body for reg in uses[a][0]} - set(writes) - {end, "sp"} - set(twice[:2] if twice else ())
                        - set(count[1:] if count else ()))
        # A register that the loop only reads and adds to another to make
        # an address holds where the table begins.
        added = {reg for a in body if at[a][0] == "add" for reg in at[a][1].split(",")[1:]} & set(inputs)
        whole = added.pop() if twice and len(added) == 1 else None
        inputs = [reg for reg in inputs if reg != whole]
        # A register that the loop only reads and that the straight code
        # before it sets to a number holds that number.
        order = [a for a, _, _ in code]
        fixed, seen, k = {}, set(), order.index(head) - 1
        while k >= 0 and len(seen) < 32 and order.index(head) - k <= 24 and succ[order[k]] == [order[k + 1]]:
            for reg in uses[order[k]][1] - seen:
                seen.add(reg)
                if at[order[k]][0] == "li" and reg in inputs:
                    fixed[reg] = int(at[order[k]][1].split(",")[1], 0) % 2**32
            k -= 1
        inputs = [reg for reg in inputs if reg not in fixed]
        choices = [[*itertools.permutations(inputs, CASE[ty][1]), ("-",) * CASE[ty][1]] if ty in CASE
                   else itertools.permutations(inputs, HELD[ty][1]) for _, ty in reads]
        reading = [sum(c, ()) for c in itertools.product(*choices)]
        reading = [rs for rs in reading if len(set(rs) - {"-"}) == len([x for x in rs if x != "-"])]
        tier = None
        if count:
            # Each value in registers, or not kept at all.
            widths = [HELD[k][1] for k in kinds]
            strong, weak = [], []
            for holds in itertools.product((True, False), repeat=len(kinds)):
                if not any(holds):
                    continue
                for regs in itertools.permutations(kept, sum(w for w, h in zip(widths, holds) if h)):
                    way, regs = (), list(regs)
                    for w, h in zip(widths, holds):
                        way += tuple(regs[:w]) if h else ("?",) * w
                        regs = regs[w if h else 0:]
                    (strong if all(holds) else weak).extend(way + (moved or "-",) + rs for rs in reading)
            ways, tier = strong + weak, len(strong)
        elif HELD[kind][0] == "record" and not twice:
            inside = list(fields_of)
            same = {f: [f"={v}" for v, ty in reads if ty == fields_of[f]] for f in inside}
            strong, weak = [], []
            for there, moving_ in itertools.permutations(kept, 2):
                rest = [reg for reg in kept if reg not in (there, moving_)]
                for held_in in itertools.permutations(inside, len(rest)):
                    places = dict(zip(held_in, rest))
                    others = [f for f in inside if f not in places]
                    for claims in itertools.product(*[same[f] + ["?"] for f in others]):
                        said = {**places, **dict(zip(others, claims))}
                        way = (there, *[said[f] for f in inside], moving_)
                        strongest = all(c != "?" or not same[f] for f, c in zip(others, claims))
                        (strong if strongest else weak).extend(way + rs for rs in reading)
            ways, tier = strong + weak, len(strong)
        elif HELD[kind][0] == "record":
            ways = []
        elif twice:
            ways = [first + (moved,) + rs for first in itertools.permutations(kept, HELD[kind][1]) for rs in reading]
        else:
            ways = [first + rs for first in itertools.permutations(kept, HELD[kind][1] + 1) for rs in reading]
        if not ways or len(ways) > MOST:
            no(f"{len(ways)} ways to place the values")
            continue
        found[name] = dict(
            head=head, leaves=after[loop["round"][0]], source=row["source"], model=path, slice=(slice_, element.split(".")[-1]),
            reads=[(v, ty.replace("Std.", ""), *(("case", CASE[ty][1]) if ty in CASE else HELD[ty])) for v, ty in reads], whole=whole,
            values=[(v, k.replace("Std.", ""), *HELD[k]) for v, k in values], count=count,
            value=(value, kind.replace("Std.", ""), HELD[kind][0], HELD[kind][1]), stride=stride, end=end, entry=entry, shift=shifts[0],
            called=called, fixed=sorted(fixed.items()), twice=twice, ways=ways,
            tier=tier if tier is not None else len(ways), record=list((fields_of or {}).items()))
    return found


def r(name):
    return f"{REG.index(name)}#5"


def text(image, name, loop, *registers):
    """The Lean file for one way to place the model's values."""
    nl = "\n"
    slice_, element = loop["slice"]
    values, count = loop["values"], loop["count"]
    value, kind, form, width = loop["value"]
    width = sum(w for _, _, _, w in values)
    value_in, moving, read_in = registers[:width], registers[width], registers[width + 1:]
    several = len(values) > 1
    # The values of the model in the state of its loop and in its result.
    in_x = [f"x{'.2' * n}.1" for n in range(len(values))]
    xi = "x" + ".2" * len(values)
    in_r = [f"r{'.2' * n}.1" for n in range(len(values) - 1)] + ["r" + ".2" * (len(values) - 1)]
    xtype = " × ".join([k for _, k, _, _ in values] + ["Usize"])
    rtype = " × ".join(k for _, k, _, _ in values)
    vnames = [v for v, _, _, _ in values]
    reads, taken = [], 0
    for v, ty, how, width in loop["reads"]:
        reads.append((v, ty, how, read_in[taken:taken + width]))
        taken += width
    twice = loop["twice"]
    p, stride = f"s.get {r(moving)}" if moving != "-" else None, loop["stride"]
    end = None if twice or count else f"s.get {r(loop['end'])}"
    head, leaves = f"{loop['head']:#x}#32", f"{loop['leaves']:#x}#32"
    def held_(v):
        terms = in_x if v == "x.1" else in_r
        said, at_ = [], 0
        for term, (_, _, form_, w) in zip(terms, values):
            if value_in[at_] != "?":
                said.append(held(form_, value_in[at_:at_ + w], term))
            at_ += w
        return " ∧ ".join(said) or "True"
    qargs = qnames = ""
    # The fields of an entry, seen from the moving register; a field with
    # cases gets a definition of its own.
    fields, definitions, told = [], [KEPT[kind]] if form == "maybe" else [], None
    maybe_ = form in ("maybe", "record")
    for n, (f, ty, _, arms) in enumerate(loop["entry"]):
        shifted = lambda text: re.sub(r"\bp \+ (\d+)#32|\bp\b", lambda g: place(int(g.group(1) or 0) - loop["shift"]), text)
        if len(arms) == 1:
            said = [shifted(c).replace("w (", "s.word (").replace("b (", "s.mem (").replace(arms[0][0], f"t.{f}") for c in arms[0][2]]
            fields.append((f"f{n}", " ∧ ".join(said)))
        else:
            lines = "\n".join(f"  | {d} => {shifted(' ∧ '.join(cs)) or 'True'}" for d, _, cs in arms)
            definitions.append(f"/-- How `{f}` of an entry lies in memory, seen from the register that the loop\nmoves, by what the debug information says. -/\n"
                               f"def Told (w : Word → Word) (p : Word) : {ty} → Prop\n{lines}\n")
            fields.append((f"f{n}", f"Told s.word p t.{f}"))
            told = (n, f, arms[0][1])
    read_fields, opened = [], ""
    for n, (v, _, how, regs) in enumerate(reads):
        if how != "case":
            read_fields.append((f"r{n}", held(how, regs, v)))
        elif set(regs) == {"-"}:
            read_fields.append((f"r{n}", f"{v} = none"))
            opened += f"\n    subst hr{n}"
        else:
            read_fields.append((f"r{n}", f"∃ x, {v} = some x ∧ {held(CASE['Option Std.' + reads[n][1].removeprefix('Option ')][0], regs, 'x')}"))
            opened += f"\n    obtain ⟨_, rfl, hr{n}⟩ := hr{n}"
    read_fields += [(f"c{n}", f"s.get {r(reg)} = {c}#32") for n, (reg, c) in enumerate(loop["fixed"])]
    read_args = " ".join(f"({v} : {ty})" for v, ty, _, _ in reads)
    if form == "record":
        # What is kept of the record, for this way.
        claims = [f"s.get {r(value_in[0])} = 1#32"]
        for (f, ty), where in zip(loop["record"], value_in[1:]):
            if where.startswith("="):
                claims.append(f"e.{f} = {where[1:]}")
            elif where != "?":
                claims.append(FORM[HELD[ty][0]](f"s.get {r(where)}", f"e.{f}"))
        definitions.append(f"/-- What the registers keep of an entry that is there or not. -/\n"
                           f"def Kept (s : State) {read_args} : {kind} → Prop\n"
                           f"  | .none => s.get {r(value_in[0])} = 0#32\n  | .some e => {' ∧ '.join(claims)}\n")
        qargs, qnames = read_args + " ", " ".join(v for v, _, _, _ in reads) + " "
        held_ = lambda v: f"Kept s {qnames}{v}"
    read_names = " ".join(v for v, _, _, _ in reads)
    shown = " ".join("_" if how == "case" else v for v, _, how, _ in reads)
    known = f"\n  try simp only [hst, Told] at hf{told[0]}" if told else ""
    known += "\n  try simp only [Kept] at hl" if maybe_ else ""
    known += "\n  try casesm* _ ∧ _"
    parts = [f"rcases hst : {slice_}.val[i.val].{told[1]} with {told[2]}"] if told else []
    parts += [f"rcases {value} with _ | {value}"] if maybe_ else []
    holes = ", ".join(["?_"] * (1 + len(read_fields)))
    keep = "first | rfl | (tidy; done) | (tidy; with_reducible assumption)"
    keep_reads = "".join(f"\n         · first | rfl | (tidy; done) | (tidy; with_reducible assumption) | exact ⟨_, rfl, by {keep}⟩"
                         for _ in read_fields)
    looked = "".join(f", {c}" for c in loop["called"])
    if count:
        c, n_ = (f"s.get {r(reg)}" for reg in count)
        table = f"""
  table : ∀ j (h : {xi}.val + j < {slice_}.val.length),
    Entry s ({p} + BitVec.ofNat 32 ({stride} * j)) {slice_}.val[{xi}.val + j]""" if p else ""
        progress = f"""  cnt : ({c}).toNat = {xi}.val
  len : ({n_}).toNat = {slice_}.val.length
  more : {xi}.val < {slice_}.val.length{table}"""
        names = "hcnt, hlen, hmore" + (", htable" if p else "")
        counts = "first | bv_omega | scalar_tac"
        moves = f"""
         · intro j hj
           simp only [] at hj
           exact (htable (j + 1) (by scalar_tac)).of_word (fun a => by tidy) (by first | rfl | tidy)
             (by tidy; bv_omega) (getElem_congr_idx (by scalar_tac))""" if p else ""
        close = f"""      try simp only [one_usize] at *
      have hi1 : i2.val = i.val + 1 := by scalar_tac
      first
      | (exfalso; omega)
      | (exfalso; bv_omega)
      | (have harr : {n_} = {c} + 1#32 := by with_reducible assumption
         refine Leads.here (Or.inr ⟨by tidy, ?_, by {counts}⟩)
         value_holds)
      | (have harr : ¬{n_} = {c} + 1#32 := by with_reducible assumption
         refine Leads.here (Or.inl ⟨by is_loaded, by tidy, {holes}, ?_, ?_, by {counts}{", ?_" if p else ""}⟩)
         · value_holds{keep_reads}
         · tidy; {counts}
         · first | (tidy; done) | (tidy; with_reducible assumption){moves})))))

"""
    elif twice:
        turn, other = (f"s.get {r(reg)}" for reg in twice[:2])
        ones = [f"one{n}" for n in range(len(twice[2]))]
        whole = loop["whole"]
        alls = ["all0", "all1"] if whole else []
        progress = f"""  count : {slice_}.val.length = 2
  more : {xi}.val < {slice_}.val.length
  turn : {turn} = BitVec.ofNat 32 {xi}.val
{"".join(f"  {one} : s.get {r(reg)} = BitVec.ofNat 32 {xi}.val{nl}" for one, reg in zip(ones, twice[2]))}  table : ∀ j (h : {xi}.val + j < {slice_}.val.length),
    Entry s (if j = 0 then {p} else {other}) {slice_}.val[{xi}.val + j]"""
        for k in range(2 if whole else 0):
            progress += f"\n  all{k} : ∀ h : {k} < {slice_}.val.length, Entry s ({place(k * stride + loop['shift']).replace('p', f's.get {r(whole)}', 1)}) {slice_}.val[{k}]"
        names = ", ".join(["hcount, hmore, hturn"] + [f"h{one}" for one in ones] + ["htable"] + [f"h{a}" for a in alls])
        parts.append("rcases (show i.val = 0 ∨ i.val = 1 by omega) with hi0 | hi0")
        known += f"\n  simp only [hi0] at hturn {' '.join(f'h{one}' for one in ones)}"
        for k in range(2 if whole else 0):
            known += f"\n  have ⟨{', '.join(f'hz{k}_{n}' for n in range(len(fields)))}⟩ := hall{k} (by omega)"
            known += f"\n  try simp only [BitVec.add_assoc, BitVec.reduceAdd] at {' '.join(f'hz{k}_{n}' for n in range(len(fields)))}"
        count = "\n         · tidy; first | rfl | (rw [show i2.val = 1 by scalar_tac])"
        close = f"""      first
      | (exfalso; omega)
      | (refine Leads.here (Or.inr ⟨by tidy, ?_, by scalar_tac⟩)
         value_holds)
      | (refine Leads.here (Or.inl ⟨by is_loaded, by tidy, {holes}, hcount, by scalar_tac, {", ".join(["?_"] * (2 + len(ones)))}{"".join(f", fun h => (h{a} h).of_word (fun a => by tidy) (by first | rfl | tidy) (by tidy) rfl" for a in alls)}⟩)
         · value_holds{keep_reads}{count * (1 + len(ones))}
         · intro j hj
           obtain rfl : j = 0 := by scalar_tac
           exact (htable 1 (by scalar_tac)).of_word (fun a => by tidy) (by first | rfl | tidy)
             (by simp only [↓reduceIte, Nat.succ_ne_zero]; tidy) (getElem_congr_idx (by scalar_tac)))))))

"""
    else:
        progress = f"""  rest : Steps ({p}) ({end}) {stride} ({slice_}.val.length - {xi}.val)
  more : {xi}.val < {slice_}.val.length
  table : ∀ j (h : {xi}.val + j < {slice_}.val.length),
    Entry s ({p} + BitVec.ofNat 32 ({stride} * j)) {slice_}.val[{xi}.val + j]"""
        names = "hrest, hmore, htable"
        close = f"""      first
      | (exfalso; omega)
      | (have harr : {p} + {stride}#32 = {end} := by with_reducible assumption
         have one := Steps.one hrest (by omega) (by decide) harr
         clear harr
         refine Leads.here (Or.inr ⟨by tidy, ?_, by scalar_tac⟩)
         value_holds)
      | (have harr : ¬{p} + {stride}#32 = {end} := by with_reducible assumption
         have ⟨rest, two⟩ := Steps.step hrest (by omega) harr
         clear harr
         refine Leads.here (Or.inl ⟨by is_loaded, by tidy, {holes}, ?_, by scalar_tac, ?_⟩)
         · value_holds{keep_reads}
         · exact Steps.of_eq rest (by tidy) (by tidy) (by simp only []; scalar_tac)
         · intro j hj
           simp only [] at hj
           exact (htable (j + 1) (by scalar_tac)).of_word (fun a => by tidy) (by first | rfl | tidy)
             (by tidy; bv_omega) (getElem_congr_idx (by scalar_tac)))))))

"""
    # In a table of two entries, an entry that the model reads by a number
    # is the first or the second.
    which = """
       rw [hcount] at hb
       rcases first_or_second hb with hb0 | hb0 <;> simp only [hb0] at *""" if twice else ""
    late = "\n      try simp only [hi0] at *" if twice else ""
    # Inside `first` the first case that fails ends the whole attempt: a
    # way that does not hold is refused without the other cases being run.
    split = "    first | (" + " <;> ".join(parts + ["one_round"]) + ') | fail "refused"'
    maybe = """
  | (simp only [Kept]; (try simp only [hi0]); first | (tidy; done) | (and_intros <;> first | (tidy; done) | (tidy; first | (with_reducible assumption) | bv_omega | choices | scalar_tac)) | (exfalso; choices))""" if maybe_ else ""
    both = """
  | (and_intros <;> (first | (tidy; done) | (tidy; (first | (with_reducible assumption) | bv_omega | choices | scalar_tac))))
  | (exfalso; choices)""" if several else ""
    nl = "\n"
    he = f"""
    have he := htable 0 (by omega){opened}
    simp only [Nat.mul_zero, Nat.add_zero, BitVec.add_zero, ↓reduceIte] at he
    obtain ⟨{", ".join(f"hf{n}" for n in range(len(fields)))}⟩ := he""" if p else opened
    an_entry = f"""/-- One entry, seen from the register that the loop moves. -/
structure Entry (s : State) (p : Word) (t : {element}) : Prop where
{nl.join(f"  {f} : {what}" for f, what in fields)}

theorem Entry.of_word {{s u : State}} {{p q : Word}} {{t t' : {element}}} (h : Entry s p t)
    (hw : ∀ a, u.word a = s.word a) (hm : u.mem = s.mem) (ep : q = p) (et : t' = t) : Entry u q t' := by
  subst ep et
  have e : u.word = s.word := funext hw
  exact ⟨{", ".join(f"by first | (rw [e]; exact h.{f}) | (rw [hm]; exact h.{f})" for f, _ in fields)}⟩
""" if p else ""
    spans = [value_in[sum(x[3] for x in values[:n]):][:values[n][3]] for n in range(len(values))]
    wrote = (", ".join(f"`{v}` " + ("not kept" if regs[0] == "?" else f"in `{' and '.join(regs)}`") for (v, _, _, _), regs in zip(values, spans))
             if count else f"`{value}` in `{' and '.join(value_in)}`")
    return f"""import MC.Image.{image}
import MC.Find.Loop

/-!
# The loop at {loop['head']:#x} against `{loop['model']}`

Written by `tools/find.py` for `{loop['source']}`: {wrote}, the entries
through `{moving}`{''.join(f', `{bare(v)}` in `{' and '.join(regs)}`' for v, _, _, regs in reads)}.
-/

open MC MC.Image.{image}
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.{image}.{name}

{nl.join(definitions)}
{an_entry}
/-- At the first instruction, with entries left. -/
structure Head ({slice_} : Slice {element}) {read_args} (x : {xtype}) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = {head}
  value : {held_("x.1")}
{"".join(f"  {f} : {what}{nl}" for f, what in read_fields)}{progress}

/-- Behind the loop, with no entry left. The machine asks at the end of a
round whether one is left, the model at its beginning. -/
def Out ({slice_} : Slice {element}) {qargs}(x : {xtype}) (s : State) : Prop :=
  s.pc = {leaves} ∧ ({held_("x.1")}) ∧ {xi}.val = {slice_}.val.length

def R ({slice_} : Slice {element}) {read_args} (x : {xtype}) (s : State) : Prop :=
  Head {slice_} {read_names} x s ∨ Out {slice_} {qnames}x s

def Q {qargs}(r : {rtype}) (s : State) : Prop := s.pc = {leaves} ∧ ({held_("r")})

set_option hygiene false in
/-- The value that the model has now is the one in the registers. -/
local macro "value_holds" : tactic => `(tactic| first
  | (tidy; done)
  | (tidy; (first | (with_reducible assumption) | bv_omega | choices)){maybe}{both})

set_option hygiene false in
/-- One round, for an entry of which what the model asks is known. -/
local macro "one_round" : tactic => `(tactic| ({known}
  try simp only [hst, bind_ok, lift{looked}]
  repeat' first
    | simp only [bind_ok, bind_assoc_eq, Aeneas.Std.bind_assoc, lift, ↓reduceIte, eq_self, Bool.true_eq_false, Bool.false_eq_true{looked}]
    | split
    | (with_reducible refine Gen.Returns.bind (index_returns _ _) fun _ hb => ?_
       obtain ⟨hb, rfl⟩ := hb{which})
  all_goals (
    try simp only [bind_ok, lift]
    first
      | (refine Gen.Returns.bind (add_returns _ _) fun n2 hn2 => ?_
         try dsimp only
         try simp only [bind_ok, lift]
         refine Gen.Returns.bind (add_returns _ _) fun i2 hi2 => Gen.Returns.ok_iff.mpr ?_)
      | (refine Gen.Returns.bind (add_returns _ _) fun i2 hi2 => Gen.Returns.ok_iff.mpr ?_)
    show Leads s (R {slice_} {shown} ({'_, ' * len(values)}i2))
    mstep
    walk_all {leaves}, {head}
    all_goals (
      subst_vars{late}
      try simp only [ones_or, BitVec.zero_or, UScalar.lt_equiv, Nat.not_lt, bne_iff_ne, ne_eq,
        Decidable.not_not, UScalar.eq_equiv_bv_eq] at *
{close}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
theorem round ({slice_} : Slice {element}) {read_args} : ∀ x s, R {slice_} {read_names} x s →
    Gen.Returns ({loop['model']}.body {slice_} {read_names} {' '.join(in_x)} {xi}) (Goes (R {slice_} {read_names}) (Q {qnames.strip()}) s) := by
  rintro ⟨{', '.join(vnames)}, i⟩ s (h | ⟨hpc, hl, hi⟩)
  · obtain ⟨hload, hpc, hl, {"".join(f"h{f}, " for f, _ in read_fields)}{names}⟩ := h{he}
    simp only at hl {names.replace(",", "")} ⊢
    unfold {loop['model']}.body
    simp only []
    split
    case isFalse hc => exact absurd (by scalar_tac) hc
    refine Gen.Returns.bind (index_returns _ _) fun entry ⟨_, he⟩ => ?_
    subst he
{split}
  · try simp only at hl hi ⊢
    unfold {loop['model']}.body
    try simp only []
    split
    case isTrue hc => exact absurd hc (by scalar_tac)
    exact Gen.Returns.ok_iff.mpr (Leads.here ⟨hpc, hl⟩)

/-- The loop: where the model's loop returns a value, the machine arrives
behind the loop with what this file says of that value in the registers. -/
theorem loop ({slice_} : Slice {element}) {read_args} {' '.join(f"({v} : {k})" for v, k, _, _ in values)} (i : Usize) (s : State)
    (h : R {slice_} {read_names} ({', '.join(vnames)}, i) s) :
    Gen.Returns ({loop['model']} {slice_} {read_names} {' '.join(vnames)} i) fun r => Leads s (Q {qnames}r) :=
  loop_leads _ (R {slice_} {read_names}) (Q {qnames.strip()}) (fun ⟨a, b⟩ s h => round {slice_} {read_names} (a, b) s h) ({', '.join(vnames)}, i) s h

#print axioms loop

end MC.Find.{image}.{name}
"""


def main():
    image, program, table = sys.argv[1:4]
    only = sys.argv[4:]
    rows = json.loads(pathlib.Path(table).read_text())
    loops = describe(program, "dertos_trap", rows)
    failed, lines = False, []
    for name, loop in loops.items():
        if only and name not in only:
            continue
        if isinstance(loop, tuple):
            head, source, why = loop
            lines.append(f"| {head:#x} | `{source}` | | | | {why} |")
            continue
        module = f"MC/Find/{image}/{name}"

        def verdict(way):
            return trial.Trial(module, text(image, name, loop, *way)).verdict(module, 900)

        # The ways that say most of the value first; those that say less
        # only if none of them holds.
        tried = loop["ways"][:loop["tier"]]
        said = list(trial.each(tried, verdict))
        if True not in said and loop["tier"] < len(loop["ways"]):
            tried = loop["ways"]
            said += list(trial.each(tried[loop["tier"]:], verdict))
        proven = [way for way, yes in zip(tried, said) if yes]
        # A way that says less than another one that holds is not counted.
        less = lambda a, b: a != b and all(x == y or x == "?" for x, y in zip(a, b))
        proven = [way for way in proven if not any(less(way, other) for other in proven)]
        lines.append(f"| {loop['head']:#x} | `{loop['source']}` | {len(said)} | {len(proven)} | {said.count(False)} | "
                     + (", ".join(proven[0]) if len(proven) == 1 else "") + " |")
        print(lines[-1], flush=True)
        if len(proven) == 1:
            file = HERE / f"lean/{module}.lean"
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_text(text(image, name, loop, *proven[0]))
        else:
            failed = True
    print("\n| Loop | Of the source | Ways | Proven | Refused | Registers, or why it is not tried |\n|---|---|---|---|---|---|")
    print("\n".join(lines))
    sys.exit(failed)


if __name__ == "__main__":
    main()
