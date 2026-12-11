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
import subprocess
import sys

sys.path.insert(0, str(pathlib.Path(__file__).parent))
import carried
import hints
import enter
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
  | .some x => there = 1#32 ∧ word = BitVec.ofNat 32 x.val ∧ x.val < 2 ^ 32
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
    found, names, named_ = {}, {}, {}
    rows = [row for row in rows if row["kind"] == "core"]
    for row in rows:
        short = row["function"].split("::")[-1].capitalize()
        names[short] = names.get(short, 0) + 1
        named_[row["head"]] = short + ("" if names[short] == 1 else str(names[short]))
    # A loop with a loop inside after that one: it uses its description.
    for row in sorted(rows, key=lambda row: len(loops[row["head"]]["body"])):
        head, loop = row["head"], loops[row["head"]]
        body = sorted(loop["body"])
        path = row["function"].removeprefix("dertos_core::").replace("::", ".") + "_loop"
        name = named_[head]
        inner_heads = [h for h in loops if h != head and h in loop["body"]]
        # The instructions of the loop itself, without those of a loop inside.
        own = [a for a in body if not any(a in loops[h]["body"] for h in inner_heads)]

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
        # The slice that the loop goes through; one more may be a table
        # that the model reads at a place that an entry names.
        through_ = re.search(r"← Slice\.index_usize (\S+) i\n", inner)
        looped = [x for x in slices if through_ and x[0] == through_.group(1)]
        if len(looped) != 1 or len(slices) > 2 or arguments[-1] != ("i", "Std.Usize") or len(arguments) < 2 + len(kinds):
            no("the model's loop is not over one slice with a counter")
            continue
        (slice_, element), values = looped[0], arguments[-1 - len(kinds):-1]
        reads = [x for x in arguments[:-1 - len(kinds)] if x[0] != slice_]
        applied = " ".join(v for v, _ in arguments[:-1 - len(kinds)])
        tables = [x for x in slices if x[0] != slice_]
        value, kind = values[0]
        # A value that is a record that is there or not: a register says
        # whether, and a field of it is in a register, is equal to a value
        # that the model only reads, or is not kept.
        fields_of = record(model, kind.removeprefix("Option ")) if kind.startswith("Option ") and HELD.get(kind, ("record",))[0] == "record" else None
        if fields_of and all(ty in ("Std.Usize", "Std.U32") for ty in fields_of.values()):
            HELD[kind] = ("record", 1 + len(fields_of))
        # A loop whose value is the slice itself changes entries of it.
        stores = kinds == [f"Slice {element}"] and values[0][0] == slice_
        if stores:
            HELD[kind] = ("table", 0)
        # The loop of the model takes its arguments in an order of its own.
        whole_loop = re.search(rf"^def {re.escape(path)}\n((?:  .*\n)+?)  :=", model, re.M)
        call = " ".join(re.findall(r"\((\S+) : ", whole_loop.group(1))) if whole_loop else None
        if ([ty for _, ty in values] != kinds or [k.strip("()") for k in m.group(3).strip("()").split(" × ")] != kinds
                or any(k not in HELD for k in kinds) or (len(kinds) > 1 and any(HELD[k][0] in ("maybe", "record") for k in kinds))
                or any(ty not in HELD and ty not in CASE and not ty.startswith("Slice ") for _, ty in reads)):
            no("a value of the model is of a type without a form in a word")
            continue
        # The machine: one way round, by a `bne` of a register that one
        # `addi` moves and one that the loop does not write.
        writes = {}
        for a in body:
            for reg in uses[a][1]:
                writes.setdefault(reg, []).append(a)
        stored = [a for a in body if at[a][0] in outline.STORE]
        if any(carried.call(*at[a]) for a in body) or (stored and not stores):
            no("the loop calls or stores")
            continue
        round_at, leaves = loop["round"][0], after[loop["round"][0]]
        op, args = at[round_at]
        # A branch out just before a `j` back is a branch back whose other
        # way leads out.
        prior = [a for a in body if round_at in succ[a]]
        if len(loop["round"]) == 1 and op == "j" and len(prior) == 1 and after[prior[0]] == round_at and at[prior[0]][0] == "beq":
            round_at, op, args = prior[0], "bne", at[prior[0]][1]
            leaves = outline.target(args)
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
            for a in reversed([a for a in own if a < loop["round"][0]]):
                if len(succ[a]) != 1 or at[a][0] in ("j", "jal", "jalr"):
                    break
                tail.insert(0, a)
                if any(a in succ[b] for b in body if after.get(b) != a):
                    break
            last = {reg: a for a in tail for reg in uses[a][1]}
            test = at[last[asked]] if asked in last else ("", "")
            turn = test[1].split(",")[1] if test[0] == "andi" and test[1].split(",")[2:] == ["1"] else None
            based = {g.group(1) for a in own if at[a][0] == "lw" and (g := re.search(r"\((\w+)\)$", at[a][1]))} - {"sp"}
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
        if stores and (inner_heads or call is None
                       or any(at[a][0] != "sw" or not at[a][1].endswith(f"({moved if twice else moving[0][0]})") for a in stored)):
            no("the loop stores, and not words of the entry that a register moves through")
            continue
        count = indexed = again = None
        if twice is None and at[writes[moving[0][0]][0]][1].split(",")[-1] in ("1", "0x1"):
            # A register that counts the rounds up to one that holds how
            # many there are; the entries, if the loop loads any, through
            # one more register that one `addi` moves.
            count, end = tuple(moving[0]), None
            bases = {g.group(1) for a in own if at[a][0] in ("lw", "lbu") and (g := re.search(r"\((\w+)\)$", at[a][1]))}
            # The loop may load through a copy of the register that moves.
            copies = {b: at[a][1].split(",")[1] for b in bases for a in writes.get(b, []) if at[a][0] == "mv"}
            raw, bases = bases, {copies.get(b, b) for b in bases}
            moves_ = lambda b: len(writes.get(b, [])) == 1 and at[writes[b][0]][0] == "addi" and at[writes[b][0]][1].split(",")[-2] == b
            if len(bases) == 1 and not moves_(min(bases)):
                # The place of an entry made from the counter and a
                # register that the loop does not write: read off the
                # instructions from the first one to the first load.
                via, made = min(bases), {}
                term = lambda reg: made.get(reg, reg)
                wrap = lambda t: f"({t})" if " " in t else t
                for a in sorted(own):
                    op_, ops = at[a][0], at[a][1].split(",")
                    if a < head or len(succ[a]) != 1:
                        continue
                    if op_ in ("lw", "lbu") and at[a][1].endswith(f"({via})"):
                        first_load = a
                        break
                    if op_ == "slli":
                        made[ops[0]] = f"{wrap(term(ops[-2]))} <<< {int(ops[-1], 0)}"
                    elif op_ == "add":
                        made[ops[0]] = f"{term(ops[-2])} + {wrap(term(ops[-1]))}"
                    elif op_ == "mv":
                        made[ops[0]] = term(ops[1])
                    else:
                        for reg in uses[a][1]:
                            made[reg] = "?"
                atoms = set(re.findall(r"[a-z]\w*", made.get(via, "?")))
                rest_ = atoms - {count[0]}
                if "?" in made.get(via, "?") or len(rest_) != 1 or min(rest_) in writes or count[0] not in atoms:
                    no("the loop does not load through one register that moves")
                    continue
                indexed = dict(via=via, base=min(rest_), load=first_load, place=re.sub(r"[a-z]\w*", lambda g: "c" if g.group(0) == count[0] else "b", made[via]))
                moved, stride = None, None
            elif len(raw) > 1 and len([b for b in raw if moves_(b)]) == 1 and not tables and all(b in writes for b in raw):
                # One register moves through the entries; through places
                # that the loop adds up it reads the same table again, at
                # an entry that a value names.
                moved = next(b for b in raw if moves_(b))
                stride = int(at[writes[moved][0]][1].split(",")[-1], 0)
                again = True
            elif len(bases) > 1 or any(not moves_(b) for b in bases):
                no("the loop does not load through one register that moves")
                continue
            else:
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
        if moved is None and not indexed:
            fields = []
        laid = layout(dies, element.split(".")[-1], fields) if fields and all(bare(f) in types for f in fields) else None
        if laid and (twice or indexed):
            stride = laid[0]
        if (moved is not None or indexed) and (not laid or laid[0] != stride):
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
        if entry is None or ((moved is not None or indexed) and not entry) or sum(len(arms) > 1 for _, _, _, arms in entry) > 1:
            no("the model reads a field of a type without a form in memory")
            continue
        # Where the moving register points inside an entry: every word
        # that the loop loads is a word of a field, and the first word of
        # every field is loaded.
        through = [indexed["via"]] if indexed else [moved] + ([b for b, c in copies.items() if c == moved] if count else [])
        loads = {int(g.group(1), 0) for a in own if at[a][0] in ("lw", "lbu") and (g := re.search(rf",(-?\w+)\(({'|'.join(map(str, through))})\)", at[a][1]))}
        shifts = [0] if moved is None and not indexed else [d for d in range(stride) if loads <= {w - d for w in lay.words} and {w - d for w in first} <= loads]
        if stores and entry and len(shifts) == 1:
            # A loop that stores leaves the other fields of an entry as
            # they are: the theorem says so for each that has one form.
            others = [f for f in sorted(record(model, element) or {}) if f not in fields and bare(f) in members]
            places = layout(dies, element.split(".")[-1], others)
            for f in others if places else []:
                arms = Layout(dies, model).arms(Layout(dies, model).of(members[bare(f)]), types[bare(f)], places[1][f])
                if arms and len(arms) == 1 and places[1][f] - shifts[0] >= 0:
                    entry.append((f, types[bare(f)], places[1][f], arms))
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
        if again:
            tables = [(slice_, element)]
        whole = added.pop() if (twice or tables) and len(added) == 1 else None
        inputs = [reg for reg in inputs if reg != whole and not (indexed and reg == indexed["base"])]
        # A loop inside: the model calls a function that is the loop of
        # the model that the loop inside was found for. What that loop
        # needs at its first instruction, the loop around it keeps: its
        # table, from a register that the loop around does not write, and
        # that the table is not empty.
        inside = None
        if inner_heads:
            inn = found.get(named_.get(inner_heads[0]))
            texts = [g.group(1) for c in called if (g := re.search(rf"^def {re.escape(c)}\n((?:.*\n)+?)\n", model, re.M))]
            if (len(inner_heads) != 1 or not isinstance(inn, dict) or inn["twice"] or inn["count"] or inn["table"] or len(tables) != 1
                    or inn["slice"][0] != tables[0][0] or not any(inn["model"] + " " in t for t in texts)):
                no("the loop inside is not one with a theorem of the form that can be used")
                continue
            before_ = max(a for a in own if a < inner_heads[0])
            source = at[before_][1].split(",")[1] if at[before_][0] == "mv" and at[before_][1].split(",")[0] == inn["moved"] else inn["moved"]
            guards = sorted({at[a][1].split(",")[0] for a in own if at[a][0] in ("beqz", "bnez")
                             or at[a][0] in ("beq", "bne") and at[a][1].split(",")[1] == "zero"} & set(inputs))
            if source in writes or inn["end"] in writes:
                no("the table of the loop inside is not in registers that the loop keeps")
                continue
            inside = dict(name=named_[inner_heads[0]], loop=inn, source=source, guards=guards)
            inputs = [reg for reg in inputs if reg not in (source, inn["end"], *guards)]
            tables = []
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
        # A table of two rows, which begin where a register says that the
        # loop adds to a place; of a row, the fields that the functions
        # called read, laid out by the debug information.
        table = None
        if tables:
            tname, telement = tables[0]
            texts = [g.group(1) for c in called if (g := re.search(rf"^def {re.escape(c)}\n((?:.*\n)+?)\n", model, re.M))]
            texts += [inner] if again else []
            tfields = sorted({f for t in texts for v, at_ in re.findall(r"let (\S+) ← Slice\.index_usize \S+ (\S+)\n", t)
                              if not (again and at_ == "i") for f in re.findall(rf"\b{re.escape(v)}\.(«?\w+»?)", t)})
            ttypes = {bare(f): ty for f, ty in (record(model, telement) or {}).items()}
            tlaid = layout(dies, telement.split(".")[-1], tfields) if tfields and all(bare(f) in ttypes for f in tfields) else None
            tmembers = {c.name(): c for die in dies.values() if die.tag == "DW_TAG_structure_type"
                        and die.name() == telement.split(".")[-1] for c in die.children if c.tag == "DW_TAG_member"}
            rows = tlaid and [(f, ttypes[bare(f)], tlaid[1][f], Layout(dies, model).arms(Layout(dies, model).of(tmembers[bare(f)]), ttypes[bare(f)], tlaid[1][f]))
                              for f in tfields]
            # How many rows: one more than the number that a place is
            # compared with before the table is read there.
            most = {fixed[reg] + 1 for a in body if at[a][0] in ("bltu", "bgeu") for reg in at[a][1].split(",")[:2] if reg in fixed}
            # Or as many as a register says that the loop only reads; the
            # place of a row is then made from the number that an entry
            # holds, by the instructions up to the first load from it.
            length, place_ = None, None
            if not most and whole:
                # The table read again is the one the loop goes through:
                # as long as the register that the counter runs up to.
                lengths = {reg for a in body if at[a][0] in ("bltu", "bgeu") for reg in at[a][1].split(",")[:2]
                           if (reg in inputs or again and count and reg == count[1]) and reg != whole}
                made, loaded = {}, {}
                for a in sorted(own):
                    op_, ops = at[a][0], at[a][1].split(",")
                    if op_ in ("add", "slli") and len(ops) == 2:
                        ops = [ops[0], *ops]
                    src = re.search(r"\((\w+)\)$", at[a][1])
                    if op_ in ("lw", "lbu") and src and "b" in re.findall(r"[a-z]\w*", made.get(src.group(1), "")):
                        place_ = made[src.group(1)]
                        break
                    if op_ in ("lw", "lbu"):
                        made[ops[0]] = "w"
                    elif op_ == "slli" and (ops[1] in made or again and ops[1] in kept):
                        # Read again: the row that the loop's value names.
                        made[ops[0]] = f"({made.get(ops[1], 'w')} <<< {int(ops[2], 0)})"
                    elif op_ == "add" and (ops[1] in made or ops[2] in made):
                        right = made.get(ops[2], "b" if ops[2] == whole else "?")
                        made[ops[0]] = f"{made.get(ops[1], 'b' if ops[1] == whole else '?')} + {f'({right})' if ' ' in right else right}"
                    elif op_ == "mv" and ops[1] in made:
                        made[ops[0]] = made[ops[1]]
                    else:
                        for reg in uses[a][1]:
                            made.pop(reg, None)
                if len(lengths) == 1 and place_ and "?" not in place_ and place_.count("w") >= 1 and "b" in place_:
                    length = lengths.pop()
            if not whole or (len(most) != 1 and not length) or (most and not 2 <= min(most) <= 8) or not rows or any(a is None for _, _, _, a in rows) or twice:
                no("the model reads a second table in a way without a form")
                continue
            table = dict(name=tname, element=telement.split(".")[-1], size=tlaid[0], entry=rows, base=whole,
                         rows=most.pop() if most else None, length=length, place=place_)
            inputs = [reg for reg in inputs if reg != length]
        # A value that is there or not and that the loop only reads: known
        # to be there, in a register; known not to be; or, in a function
        # that is called with it, in two registers as the loop's own value.
        pairs = lambda ty: [(f"{a}+{b}",) for a, b in itertools.permutations(inputs, 2)] if again and ty == kind and ty.replace("Std.", "") in KEPT else []
        choices = [[()] if ty.startswith("Slice ") else [*itertools.permutations(inputs, CASE[ty][1]), ("-",) * CASE[ty][1], *pairs(ty)] if ty in CASE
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
            within = list(fields_of)
            same = {f: [f"={v}" for v, ty in reads if ty == fields_of[f]] for f in within}
            strong, weak = [], []
            for there, moving_ in itertools.permutations(kept, 2):
                rest = [reg for reg in kept if reg not in (there, moving_)]
                for held_in in itertools.permutations(within, len(rest)):
                    places = dict(zip(held_in, rest))
                    others = [f for f in within if f not in places]
                    for claims in itertools.product(*[same[f] + ["?"] for f in others]):
                        said = {**places, **dict(zip(others, claims))}
                        way = (there, *[said[f] for f in within], moving_)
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
        # Registers that hold the same when the loop leaves: the code
        # behind it may read a result from either.
        same, late, k = [], set(), order.index(round_at) - 1
        aimed = {outline.target(x) for o, x in at.values() if o in outline.BRANCH or o in ("j", "jal")}
        while k >= 0 and order[k] in loop["body"] and not stores:
            o, x = at[order[k]]
            if o in outline.BRANCH or o in outline.STORE or o in ("j", "jal", "jalr", "jr") or carried.call(o, x):
                break
            if o == "mv":
                to, source = (y.strip() for y in x.split(","))
                if to not in late and source not in late and to != "zero":
                    same.append((source, to))
            late.add(outline.written(o, x))
            if order[k] in aimed:
                break
            k -= 1
        found[name] = dict(
            same=same, head=head, leaves=leaves, source=row["source"], model=path, slice=(slice_, element.split(".")[-1]),
            reads=[(v, ty.replace("Std.", ""), *(("table", 0) if ty.startswith("Slice ") else ("case", CASE[ty][1]) if ty in CASE else HELD[ty]))
                   for v, ty in reads], whole=whole, table=table, applied=applied, again=again,
            wrote=sorted(set(writes) - {'zero'}, key=REG.index), moved=moved, stores=stores, call=call, inside=inside, indexed=indexed,
            values=[(v, k.replace("Std.", ""), *HELD[k]) for v, k in values], count=count,
            value=(value, kind.replace("Std.", ""), HELD[kind][0], HELD[kind][1]), stride=stride, end=end, entry=entry, shift=shifts[0],
            called=called, fixed=sorted(fixed.items()), twice=twice, ways=ways,
            tier=tier if tier is not None else len(ways), record=list((fields_of or {}).items()))
    return found


def proven_way(image, name):
    """The way that was found for a loop, from the file written for it."""
    return re.search(r"^Registers: (.*)$", (HERE / f"lean/MC/Find/{image}/{name}.lean").read_text(), re.M).group(1).split()


def r(name):
    return f"{REG.index(name)}#5"


def stores_header(image, name, loop, registers, moving, definitions, told, offsets, said, fields):
    """What the two forms of a loop that stores have in common."""
    nl = "\n"
    hs = ", ".join(f"h{n}" for n in range(len(fields)))
    stay = []
    for n, (_, text_) in enumerate(fields):
        if n == told[0]:
            stay.append(f"  · rcases hst : t.{told[1]} with {told[2]} <;> simp only [hst, Told] at h{n} ⊢ <;>\n"
                        f"      simp only [e0{''.join(f', hw {o}#32 (by decide)' for o in offsets)}] <;> exact h{n}")
        else:
            at_ = sorted({int(g) for g in re.findall(r"p \+ (\d+)#32", text_)})
            stay.append(f"  · first\n    | (simp only [e0{''.join(f', hw {o}#32 (by decide)' for o in at_)}]; exact h{n})\n"
                        f"    | (rw [{', '.join(f'mem_of_words hw {o}#32 (by decide)' for o in at_)}]; exact h{n})")
    slice_, element = loop["slice"]
    stride = loop["stride"]
    return f"""import MC.Image.{image}
import MC.Find.Stored

/-!
# The loop at {loop['head']:#x} against `{loop['model']}`

Written by `tools/find.py` for `{loop['source']}`: the loop changes entries of
`{slice_}`, which it goes through by `{moving}`{said}.

Registers: {' '.join(registers)}
-/

open MC MC.Image.{image}
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.{image}.{name}

{nl.join(definitions)}
/-- One entry, seen from the register that the loop moves. -/
structure Entry (s : State) (p : Word) (t : {element}) : Prop where
{nl.join(f"  {f} : {text_}" for f, text_ in fields)}

/-- An entry in a state whose memory differs only outside the entry. -/
theorem Entry.near {{s u : State}} {{p : Word}} {{t : {element}}} (h : Entry s p t)
    (hw : ∀ d : Word, d.toNat + 4 ≤ {stride} → u.word (p + d) = s.word (p + d)) : Entry u p t := by
  obtain ⟨{hs}⟩ := h
  have e0 := hw 0#32 (by decide)
  rw [BitVec.add_zero] at e0
  refine ⟨{", ".join("?_" for _ in fields)}⟩
{nl.join(stay)}

theorem Entry.of_near {{s u : State}} {{p q : Word}} {{t t' : {element}}} (h : Entry s p t)
    (hw : ∀ d : Word, d.toNat + 4 ≤ {stride} → u.word (p + d) = s.word (p + d)) (ep : q = p) (et : t' = t) :
    Entry u q t' := by
  subst ep et; exact h.near hw

theorem Entry.at {{u : State}} {{p q : Word}} {{t t' : {element}}} (h : Entry u p t) (ep : q = p) (et : t' = t) :
    Entry u q t' := by
  subst ep et; exact h

"""


def stores_twice_text(image, name, loop, registers, moving, reads, definitions, told, read_fields, read_args, read_names,
                      known, opened, looked, offsets, wrote, names, keep, said, fields, made):
    """The same for a loop that the compiler unrolled for two entries: the
    second entry is where another register says, one entry behind the first."""
    nl = "\n"
    slice_, element = loop["slice"]
    stride, head, leaves = loop["stride"], f"{loop['head']:#x}#32", f"{loop['leaves']:#x}#32"
    twice = loop["twice"]
    p, turn, other, other0 = f"s.get {r(moving)}", f"s.get {r(twice[0])}", f"s.get {r(twice[1])}", f"s0.get {r(twice[1])}"
    ones = [f"one{n}" for n in range(len(twice[2]))]
    area = f"({other0} - {stride}#32) {2 * stride}"
    hones = "".join(f", h{one}" for one in ones)
    count = "\n         · tidy; first | rfl | (rw [show i2.val = 1 by scalar_tac])"
    return stores_header(image, name, loop, registers, moving, definitions, told, offsets, said, fields) + f"""/-- At the first instruction, with entries left: the one of this round
and, in the first round, the second one; in the second round the first
one, which the loop has passed, as the model has it now. -/
structure Head (s0 : State) {read_args} (x : Slice {element} × Usize) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = {head}
  wrote : {wrote} {area} s0 s
  clear : Apart entry code.size {area}
{"".join(f"  {n} : {c}{nl}" for n, c in read_fields)}  count : x.1.val.length = 2
  more : x.2.val < x.1.val.length
  turn : {turn} = BitVec.ofNat 32 x.2.val
{"".join(f"  {one} : s.get {r(reg)} = BitVec.ofNat 32 x.2.val{nl}" for one, reg in zip(ones, twice[2]))}  table : ∀ j (h : x.2.val + j < x.1.val.length),
    Entry s (if j = 0 then {p} else {other}) x.1.val[x.2.val + j]
  near : x.2.val = 0 → {p} + {stride}#32 = {other}
  here : x.2.val = 1 → {other} = {p}
  done : ∀ (_ : x.2.val = 1) (h : 0 < x.1.val.length), Entry s ({other} - {stride}#32) x.1.val[0]

/-- The table as the machine leaves it: the two entries of a slice, the
second where the register says, the first one entry before it. -/
def Whole (s : State) (r : Slice {element}) : Prop :=
  (∀ h : 0 < r.val.length, Entry s ({other} - {stride}#32) r.val[0]) ∧ ∀ h : 1 < r.val.length, Entry s ({other}) r.val[1]

/-- Behind the loop, with no entry left. The machine asks at the end of a
round whether one is left, the model at its beginning. -/
def Out (s0 : State) (x : Slice {element} × Usize) (s : State) : Prop :=
  s.pc = {leaves} ∧ {wrote} {area} s0 s ∧ Whole s x.1 ∧ x.2.val = x.1.val.length

def R (s0 : State) {read_args} (x : Slice {element} × Usize) (s : State) : Prop :=
  Head s0 {read_names} x s ∨ Out s0 x s

/-- Behind the loop: the table in memory is the model's result; of the
state `s0` that the loop began in, memory outside the table and every
register that the loop does not write. -/
def Q (s0 : State) (r : Slice {element}) (s : State) : Prop :=
  s.pc = {leaves} ∧ {wrote} {area} s0 s ∧ Whole s r

set_option hygiene false in
/-- Where the two entries are, in this round. -/
local macro "placed" : tactic => `(tactic| first | have hpl := hnear hi0 | have hpl := hhere hi0)

set_option hygiene false in
/-- The words of the other entry are as they were. -/
local macro "far" : tactic => `(tactic| (
  intro d hd
  first
  | (tidy; done)
  | (tidy
     repeat rw [State.put_word_ne _ _ (by constructor <;> bv_omega)])))

set_option hygiene false in
/-- An entry of the slice as it is now is one of the slice before. -/
local macro "same" : tactic => `(tactic| first
  | rfl
  | exact getElem_congr_idx (by scalar_tac)
  | ((try simp only [Slice.set_val_eq]); simp (disch := omega) only [List.getElem_set_ne]; first | done | exact getElem_congr_idx (by scalar_tac)))

set_option hygiene false in
/-- A field that the stores of the round leave as it was. -/
local macro "stays" : tactic => `(tactic| (
  tidy
  repeat (first | rw [State.put_word_ne _ _ (by constructor <;> bv_omega)] | rw [State.put_mem_ne _ _ (by bv_omega)])
  first | done | (with_reducible assumption)))

set_option hygiene false in
/-- The entry of this round, as it was or as the stores left it. -/
local macro "this_one" : tactic => `(tactic| first
  | exact hcur.of_near (by far) (by first | (tidy; done) | (tidy; bv_omega)) (by same)
  | (refine Entry.at (p := {p}) {made[0]} (by first | (tidy; done) | (tidy; bv_omega)) rfl <;>
       (simp only [List.getElem_set_self]
        try dsimp only
        first
        | (simp only [Told]
           (repeat' constructor) <;>
             (first | (tidy; done) | (tidy; simp (disch := decide) only [put_word_base, State.put_word_same])))
        | stays)))

set_option hygiene false in
local macro "lengths" : tactic => `(tactic| try simp only [Slice.set_val_eq, List.length_set])

set_option hygiene false in
/-- What the loop left of the state it began in. -/
local macro "wrote_in" : tactic => `(tactic| (
  repeat (with_reducible first | refine WroteIn.jump ?_ _ | refine WroteIn.set ?_ (by decide) _ | refine WroteIn.put ?_ _ _ ?_)
  all_goals first
    | (with_reducible assumption)
    | (rw [hend]; bv_omega)))

set_option hygiene false in
/-- One round, for an entry of which what the model asks is known. -/
local macro "one_round" : tactic => `(tactic| ({known}
  simp only [hi0] at hturn{"".join(f" h{one}" for one in ones)}
  placed
  have hrow : Apart entry code.size ({p}) {stride} := hclear.within (by rw [hend]; bv_omega)
  try simp only [hst, bind_ok, lift{looked}]
  repeat' first
    | simp only [bind_ok, bind_assoc_eq, Aeneas.Std.bind_assoc, lift, ↓reduceIte, eq_self, Bool.true_eq_false, Bool.false_eq_true{looked}]
    | split
    | (with_reducible refine Gen.Returns.bind (index_mut_returns _ _) fun _ hb => ?_
       obtain ⟨hb, rfl⟩ := hb)
  all_goals (
    try simp only [bind_ok, lift]
    refine Gen.Returns.bind (add_returns _ _) fun i2 hi2 => Gen.Returns.ok_iff.mpr ?_
    show Leads _ (R s0 {read_names} (_, i2))
    mstep
    walk_all {leaves}, {head}
    all_goals (
      subst_vars
      try simp only [ones_or, BitVec.zero_or, UScalar.lt_equiv, Nat.not_lt, bne_iff_ne, ne_eq,
        Decidable.not_not, UScalar.eq_equiv_bv_eq] at *
      have hi1 : i2.val = i.val + 1 := by scalar_tac
      first
      | (exfalso; omega)
      | (exfalso
         simp only [flag_zero, flag_one, wide, BitVec.lt_def, BitVec.le_def, UScalar.le_equiv, UScalar.lt_equiv, not_le, not_lt] at *
         bv_omega)
      | (refine Leads.here (Or.inr ⟨by tidy, by wrote_in, ⟨fun h => ?_, fun h => ?_⟩, by lengths; scalar_tac⟩)
         · try simp only [Slice.set_val_eq, List.length_set] at h ⊢
           exact (hdone (by omega) (by omega)).of_near (by far) (by tidy) (by same)
         · try simp only [Slice.set_val_eq, List.length_set] at h ⊢
           try simp only [hi0] at ⊢
           this_one)
      | (refine Leads.here (Or.inl ⟨by is_loaded, by tidy, by wrote_in, hclear, {"?_, " * len(read_fields)}by lengths; exact hcount, by lengths; scalar_tac, {", ".join(["?_"] * (1 + len(ones)))}, ?_, ?_, ?_, ?_⟩)
{"".join(f"         · {keep} | exact ⟨_, rfl, by {keep}⟩{nl}" for _ in read_fields)}{count.lstrip(nl) + nl}{"".join(count.lstrip(nl) + nl for _ in ones)}         · intro j hj
           simp only [] at hj
           try simp only [Slice.set_val_eq, List.length_set] at hj ⊢
           obtain rfl : j = 0 := by scalar_tac
           exact (htable 1 (by scalar_tac)).of_near (by far) (by simp only [↓reduceIte, Nat.succ_ne_zero]; tidy) (by same)
         · intro h
           exact absurd h (by scalar_tac)
         · intro _
           tidy
         · intro _ h
           try simp only [Slice.set_val_eq, List.length_set] at h ⊢
           try simp only [hi0] at ⊢
           this_one)))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
theorem round (s0 : State) {read_args} : ∀ x s, R s0 {read_names} x s →
    Gen.Returns ({loop['model']}.body {loop['applied']} x.1 x.2) (Goes (R s0 {read_names}) (Q s0) s) := by
  rintro ⟨{slice_}, i⟩ s (h | ⟨hpc, hwrote, hall, hi⟩)
  · obtain ⟨hload, hpc, hwrote, hclear, {names + ", " if names else ""}hcount, hmore, hturn{hones}, htable, hnear, hhere, hdone⟩ := h
    have he := htable 0 (by omega)
    simp only [Nat.add_zero, ↓reduceIte] at he
    have hcur := he
    obtain ⟨{made[1]}⟩ := he{opened}
    simp only at hwrote hclear hcount hmore hturn{hones.replace(",", "")} htable hnear hhere hdone ⊢
    have hend : {other0} = {other} := (hwrote.get (by decide)).symm
    unfold {loop['model']}.body
    simp only []
    split
    case isFalse hc => exact absurd (by scalar_tac) hc
    refine Gen.Returns.bind (index_returns _ _) fun entry ⟨_, he⟩ => ?_
    subst he
    first | (rcases hst : {slice_}.val[i.val].{told[1]} with {told[2]} <;> rcases (show i.val = 0 ∨ i.val = 1 by omega) with hi0 | hi0 <;> one_round) | fail "refused"
  · try simp only at hi hall hwrote ⊢
    unfold {loop['model']}.body
    try simp only []
    split
    case isTrue hc => exact absurd hc (by scalar_tac)
    exact Gen.Returns.ok_iff.mpr (Leads.here ⟨hpc, hwrote, hall⟩)

/-- The loop: where the model's loop returns a slice, the machine arrives
behind the loop with that slice as its table in memory, and has written
nothing else. -/
theorem loop {read_args} ({slice_} : Slice {element}) (i : Usize) (s0 s : State)
    (h : R s0 {read_names} ({slice_}, i) s) :
    Gen.Returns ({loop['model']} {loop['call']}) fun r => Leads s (Q s0 r) :=
  loop_leads _ (R s0 {read_names}) (Q s0) (fun ⟨a, b⟩ s h => round s0 {read_names} (a, b) s h) ({slice_}, i) s h

#print axioms loop

end MC.Find.{image}.{name}
"""


def stores_text(image, name, loop, registers, moving, reads, definitions, told, read_fields, read_args, read_names, known,
                opened, looked, fields):
    """The Lean file for a loop that changes entries of its table: what
    the theorem says of memory is the table of the model's result."""
    nl = "\n"
    slice_, element = loop["slice"]
    stride, head, leaves = loop["stride"], f"{loop['head']:#x}#32", f"{loop['leaves']:#x}#32"
    p = f"s.get {r(moving)}"
    end, end0 = (f"s.get {r(loop['end'])}", f"s0.get {r(loop['end'])}") if loop["end"] else (None, None)
    if not told or any("s.mem" in d or "b (" in d for d in definitions):
        raise ValueError("the entries have no field with cases, of words")
    # The entry as the stores leave it: the field with cases by the words
    # stored, every other field as it was.
    hs = ", ".join(f"hf{n}" for n in range(len(fields)))
    made = ("⟨" + ", ".join("?_" for _ in fields) + "⟩", hs)
    offsets = sorted({int(g) for d in definitions for g in re.findall(r"w \(p \+ (\d+)#32\)", d)})
    if any(o + 4 > stride for o in offsets):
        raise ValueError("a field lies before the place that the register moves through")
    # Borrowing an entry to change it is a step of its own in the proof.
    looked = looked.replace(", Slice.index_mut_usize", "")
    area = lambda x: f"({end0} - BitVec.ofNat 32 ({stride} * {x}.val.length)) ({stride} * {x}.val.length)"
    wrote = "WroteIn [" + ", ".join(r(reg) for reg in loop["wrote"]) + "]"
    names = ", ".join(f"h{n}" for n, _ in read_fields)
    keep = "first | rfl | (tidy; done) | (tidy; with_reducible assumption)"
    said = "".join(f', `{bare(v)}` in `{" and ".join(regs)}`' for v, _, _, regs in reads if regs)
    if loop["twice"]:
        return stores_twice_text(image, name, loop, registers, moving, reads, definitions, told, read_fields, read_args,
                                 read_names, known, opened, looked, offsets, wrote, names, keep, said, fields, made)
    return stores_header(image, name, loop, registers, moving, definitions, told, offsets, said, fields) + f"""/-- At the first instruction, with entries left: those from here on, and
those that the loop has passed, as the model has them now. -/
structure Head (s0 : State) {read_args} (x : Slice {element} × Usize) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = {head}
  wrote : {wrote} {area("x.1")} s0 s
  fits : {stride} * x.1.val.length < 2 ^ 32
  clear : Apart entry code.size {area("x.1")}
{"".join(f"  {n} : {c}{nl}" for n, c in read_fields)}  rest : Steps ({p}) ({end}) {stride} (x.1.val.length - x.2.val)
  more : x.2.val < x.1.val.length
  table : ∀ j (h : x.2.val + j < x.1.val.length),
    Entry s ({p} + BitVec.ofNat 32 ({stride} * j)) x.1.val[x.2.val + j]
  done : ∀ k (h : k < x.2.val) (h' : k < x.1.val.length),
    Entry s ({p} - BitVec.ofNat 32 ({stride} * (x.2.val - k))) x.1.val[k]

/-- The table as the machine leaves it: every entry of a slice, counted
back from where the register stops. -/
def Whole (s : State) (r : Slice {element}) : Prop :=
  ∀ k (h : k < r.val.length), Entry s ({end} - BitVec.ofNat 32 ({stride} * (r.val.length - k))) r.val[k]

/-- Behind the loop, with no entry left. The machine asks at the end of a
round whether one is left, the model at its beginning. -/
def Out (s0 : State) (x : Slice {element} × Usize) (s : State) : Prop :=
  s.pc = {leaves} ∧ {wrote} {area("x.1")} s0 s ∧ Whole s x.1 ∧ x.2.val = x.1.val.length

def R (s0 : State) {read_args} (x : Slice {element} × Usize) (s : State) : Prop :=
  Head s0 {read_names} x s ∨ Out s0 x s

/-- Behind the loop: the table in memory is the model's result; of the
state `s0` that the loop began in, memory outside the table and every
register that the loop does not write. -/
def Q (s0 : State) (r : Slice {element}) (s : State) : Prop :=
  s.pc = {leaves} ∧ {wrote} {area("r")} s0 s ∧ Whole s r

set_option hygiene false in
/-- A word of another entry is apart from a word that the round stores. -/
local macro "apart" : tactic => `(tactic| first
  | ((with_reducible refine back_apart (c := {stride}) ?_ ?_ hd ?_) <;> (first | omega | bv_omega))
  | ((with_reducible refine ahead_apart (c := {stride}) ?_ ?_ hd ?_) <;> (first | omega | bv_omega)))

set_option hygiene false in
/-- The words of another entry are as they were. -/
local macro "far" : tactic => `(tactic| (
  intro d hd
  first
  | (tidy; done)
  | (tidy
     repeat rw [State.put_word_ne _ _ (by apart)])))

set_option hygiene false in
/-- An entry of the slice as it is now is one of the slice before. -/
local macro "same" : tactic => `(tactic| first
  | exact getElem_congr_idx (by scalar_tac)
  | ((try simp only [Slice.set_val_eq]); simp (disch := omega) only [List.getElem_set_ne]; first | done | exact getElem_congr_idx (by scalar_tac)))

set_option hygiene false in
/-- A field that the stores of the round leave as it was. -/
local macro "stays" : tactic => `(tactic| (
  tidy
  repeat (first | rw [State.put_word_ne _ _ (by constructor <;> bv_omega)] | rw [State.put_mem_ne _ _ (by bv_omega)])
  first | done | (with_reducible assumption)))

set_option hygiene false in
/-- An entry that the loop has passed: one passed before, or the one of
this round, as it was or as the stores left it. -/
local macro "passed" : tactic => `(tactic| (
  rcases Nat.lt_or_eq_of_le (show k ≤ i.val by scalar_tac) with hki | hki
  · exact (hdone k hki (by scalar_tac)).of_near (by far) (by tidy; bv_omega) (by same)
  · subst hki
    first
    | exact hcur.of_near (by far) (by tidy; bv_omega) (by same)
    | (refine Entry.at (p := {p}) {made[0]} (by tidy; bv_omega) rfl <;>
         (simp only [List.getElem_set_self]
          try dsimp only
          first
          | (simp only [Told]
             (repeat' constructor) <;>
               (first | (tidy; done) | (tidy; simp (disch := decide) only [put_word_base, State.put_word_same])))
          | stays))))

set_option hygiene false in
local macro "lengths" : tactic => `(tactic| try simp only [Slice.set_val_eq, List.length_set])

set_option hygiene false in
/-- What the loop left of the state it began in. -/
local macro "wrote_in" : tactic => `(tactic| (
  lengths
  repeat (with_reducible first | refine WroteIn.jump ?_ _ | refine WroteIn.set ?_ (by decide) _ | refine WroteIn.put ?_ _ _ ?_)
  all_goals first
    | (with_reducible assumption)
    | (rw [hend]; exact Steps.word_inside hrest (by omega) (by omega) hfits (by bv_omega))))

set_option hygiene false in
/-- One round, for an entry of which what the model asks is known. -/
local macro "one_round" : tactic => `(tactic| ({known}
  try simp only [hst, bind_ok, lift{looked}]
  repeat' first
    | simp only [bind_ok, bind_assoc_eq, Aeneas.Std.bind_assoc, lift, ↓reduceIte, eq_self, Bool.true_eq_false, Bool.false_eq_true{looked}]
    | split
    | (with_reducible refine Gen.Returns.bind (index_mut_returns _ _) fun _ hb => ?_
       obtain ⟨hb, rfl⟩ := hb)
  all_goals (
    try simp only [bind_ok, lift]
    refine Gen.Returns.bind (add_returns _ _) fun i2 hi2 => Gen.Returns.ok_iff.mpr ?_
    show Leads _ (R s0 {read_names} (_, i2))
    mstep
    walk_all {leaves}, {head}
    all_goals (
      subst_vars
      try simp only [ones_or, BitVec.zero_or, UScalar.lt_equiv, Nat.not_lt, bne_iff_ne, ne_eq,
        Decidable.not_not, UScalar.eq_equiv_bv_eq] at *
      have hi1 : i2.val = i.val + 1 := by scalar_tac
      first
      | (exfalso; omega)
      | (exfalso; bv_omega)
      | (exfalso
         simp only [flag_zero, flag_one, wide, BitVec.lt_def, BitVec.le_def, UScalar.le_equiv, UScalar.lt_equiv, not_le, not_lt] at *
         bv_omega)
      | (have harr : {p} + {stride}#32 = {end} := by with_reducible assumption
         have one := Steps.one hrest (by omega) (by decide) harr
         refine Leads.here (Or.inr ⟨by tidy, by wrote_in, ?_, by lengths; scalar_tac⟩)
         intro k hk
         try simp only [Slice.set_val_eq, List.length_set] at hk ⊢
         passed)
      | (have harr : ¬{p} + {stride}#32 = {end} := by with_reducible assumption
         have ⟨rest, two⟩ := Steps.step hrest (by omega) harr
         refine Leads.here (Or.inl ⟨by is_loaded, by tidy, by wrote_in, by lengths; exact hfits, by lengths; exact hclear, {"?_, " * len(read_fields)}?_, by lengths; scalar_tac, ?_, ?_⟩)
{"".join(f"         · {keep} | exact ⟨_, rfl, by {keep}⟩{nl}" for _ in read_fields)}         · exact Steps.of_eq rest (by tidy) (by tidy) (by lengths; scalar_tac)
         · intro j hj
           simp only [] at hj
           try simp only [Slice.set_val_eq, List.length_set] at hj ⊢
           exact (htable (j + 1) (by scalar_tac)).of_near (by far) (by tidy; bv_omega) (by same)
         · intro k hk hk'
           try simp only [Slice.set_val_eq, List.length_set] at hk hk' ⊢
           passed)))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
theorem round (s0 : State) {read_args} : ∀ x s, R s0 {read_names} x s →
    Gen.Returns ({loop['model']}.body {loop['applied']} x.1 x.2) (Goes (R s0 {read_names}) (Q s0) s) := by
  rintro ⟨{slice_}, i⟩ s (h | ⟨hpc, hwrote, hall, hi⟩)
  · obtain ⟨hload, hpc, hwrote, hfits, hclear, {names + ", " if names else ""}hrest, hmore, htable, hdone⟩ := h
    have he := htable 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero, BitVec.add_zero] at he
    have hcur := he
    obtain ⟨{made[1]}⟩ := he{opened}
    simp only at hwrote hfits hclear hrest hmore htable hdone ⊢
    have hend : {end0} = {end} := (hwrote.get (by decide)).symm
    have hrow : Apart entry code.size ({p}) {stride} :=
      hclear.within (by rw [hend]; exact Steps.inside hrest (by omega) (by omega) hfits)
    unfold {loop['model']}.body
    simp only []
    split
    case isFalse hc => exact absurd (by scalar_tac) hc
    refine Gen.Returns.bind (index_returns _ _) fun entry ⟨_, he⟩ => ?_
    subst he
    first | (rcases hst : {slice_}.val[i.val].{told[1]} with {told[2]} <;> one_round) | fail "refused"
  · try simp only at hi hall hwrote ⊢
    unfold {loop['model']}.body
    try simp only []
    split
    case isTrue hc => exact absurd hc (by scalar_tac)
    exact Gen.Returns.ok_iff.mpr (Leads.here ⟨hpc, hwrote, hall⟩)

/-- The loop: where the model's loop returns a slice, the machine arrives
behind the loop with that slice as its table in memory, and has written
nothing else. -/
theorem loop {read_args} ({slice_} : Slice {element}) (i : Usize) (s0 s : State)
    (h : R s0 {read_names} ({slice_}, i) s) :
    Gen.Returns ({loop['model']} {loop['call']}) fun r => Leads s (Q s0 r) :=
  loop_leads _ (R s0 {read_names}) (Q s0) (fun ⟨a, b⟩ s h => round s0 {read_names} (a, b) s h) ({slice_}, i) s h

#print axioms loop

end MC.Find.{image}.{name}
"""


def kept_lemma(struct, element, fields, told, told_name, shift, stride):
    """That an entry or a row holds in a state whose memory is the same on
    its bytes: those from `shift` before the place it is seen from on."""
    nl = "\n"
    base = f"(p - {shift}#32)" if shift else "p"
    rewrite = "simp (disch := first | bv_omega | fail) only [hk.word_at, hk.mem_at]"
    proofs = []
    for n, _ in enumerate(fields):
        if told and n == told[0]:
            proofs.append(f"  · rcases hst : t.{told[1]} with {told[2]} <;> simp only [hst, {told_name}] at h{n} ⊢ <;>\n"
                          f"      first | ({rewrite}; exact h{n}) | exact h{n}")
        else:
            proofs.append(f"  · first | ({rewrite}; exact h{n}) | exact h{n}")
    return f"""
/-- In a state whose memory is the same on the bytes of the {struct.lower()}. -/
theorem {struct}.kept {{s u : State}} {{p q : Word}} {{t t' : {element}}} (h : {struct} s p t)
    (hk : MC.Find.Kept s u {base} {stride}) (ep : q = p) (et : t' = t) : {struct} u q t' := by
  rw [ep, et]
  obtain ⟨{", ".join(f"h{n}" for n in range(len(fields)))}⟩ := h
  refine ⟨{", ".join("?_" for _ in fields)}⟩
{nl.join(proofs)}
"""


def text(image, name, loop, *registers):
    """The Lean file for one way to place the model's values."""
    nl = "\n"
    slice_, element = loop["slice"]
    values, count = loop["values"], loop["count"]
    value, kind, form, width = loop["value"]
    width = sum(w for _, _, _, w in values)
    value_in, moving, read_in = registers[:width], registers[width], registers[width + 1:]
    # A register that holds what a register of the value holds when the
    # loop leaves: the code behind the loop may read the value there.
    twins = " ∧ ".join(f"s.get {r(a)} = s.get {r(b)}" for a, b in loop["same"] if a in value_in or b in value_in)
    also = lambda t: f"({t}) ∧ {twins}" if twins else t
    left = "refine ⟨?_, by tidy⟩\n         " if twins else ""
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
    definitions = [KEPT[kind]] if form == "maybe" else []
    maybe_ = form in ("maybe", "record")

    def facts(entry, shift, name_):
        fields, told = [], None
        for n, (f, ty, _, arms) in enumerate(entry):
            shifted = lambda text: re.sub(r"\bp \+ (\d+)#32|\bp\b", lambda g: place(int(g.group(1) or 0) - shift), text)
            if len(arms) == 1:
                said = [shifted(c).replace("w (", "s.word (").replace("b (", "s.mem (").replace(arms[0][0], f"t.{f}") for c in arms[0][2]]
                fields.append((f"f{n}", " ∧ ".join(said)))
            else:
                lines = "\n".join(f"  | {d} => {shifted(' ∧ '.join(cs)) or 'True'}" for d, _, cs in arms)
                definitions.append(f"/-- How `{f}` of an entry lies in memory, seen from the register that the loop\nmoves, by what the debug information says. -/\n"
                                   f"def {name_} (w : Word → Word) (p : Word) : {ty} → Prop\n{lines}\n")
                fields.append((f"f{n}", f"{name_} s.word p t.{f}"))
                told = (n, f, arms[0][1])
        return fields, told

    fields, told = facts(loop["entry"], loop["shift"], "Told")
    table = loop["table"]
    rows, told2 = facts(table["entry"], 0, "Told2") if table else ([], None)
    read_fields, opened, cased = [], "", []
    for n, (v, _, how, regs) in enumerate(reads):
        if how == "table":
            continue
        if how != "case":
            read_fields.append((f"r{n}", held(how, regs, v)))
        elif "+" in regs[0]:
            there, word_ = regs[0].split("+")
            read_fields.append((f"r{n}", f"Given (s.get {r(there)}) (s.get {r(word_)}) {v}"))
            cased.append((n, v))
            if not any("def Given" in d for d in definitions):
                definitions.append("/-- A number that is there or not and that the loop only reads, in two words. -/\n"
                                   "def Given (there word : Word) : Option Usize → Prop\n"
                                   "  | .none => there = 0#32\n  | .some x => there = 1#32 ∧ word.toNat = x.val\n")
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
    known += "".join(f"\n  try simp only [Given] at hr{n}" for n, _ in cased)
    known += "\n  try casesm* _ ∧ _"
    if loop["indexed"]:
        # The facts of the entry in the form in which the machine adds.
        known += "\n  try simp only [BitVec.add_assoc, BitVec.reduceAdd] at *"
    parts = [f"rcases hst : {slice_}.val[i.val].{told[1]} with {told[2]}"] if told else []
    parts += [f"rcases {value} with _ | {value}"] if maybe_ else []
    parts += [f"rcases {v} with _ | {v}" for _, v in cased]
    holes = ", ".join(["?_"] * (1 + len(read_fields)))
    keep = "first | rfl | (tidy; done) | (tidy; with_reducible assumption)"
    keep_reads = "".join(f"\n         · first | rfl | (tidy; done) | (tidy; with_reducible assumption) | exact ⟨_, rfl, by {keep}⟩"
                         " | (simp only [Given]; first | (tidy; done) | (tidy; with_reducible assumption) | (and_intros <;> first | (tidy; done) | (tidy; with_reducible assumption)))"
                         for _ in read_fields)
    looked = "".join(f", {c}" for c in loop["called"])
    if loop["stores"]:
        return stores_text(image, name, loop, registers, moving, reads, definitions, told, read_fields, read_args, read_names,
                           known, opened, looked, fields)
    indexed = loop["indexed"]
    # The place of an entry is made by the first instructions of a round:
    # the machine goes to the first load, and the values it made are put
    # back as what they were made from, which is the form of the table.
    to_load = lambda n: "".join(f"\n{' ' * n}{line}" for line in ("mstep", f"walk_all {indexed['load']:#x}#32", "subst_vars")) if indexed else ""
    # Only from the head: behind a loop inside, the round is past its loads.
    first_load = f"\n    try (show Leads s _; mstep; walk_all {indexed['load']:#x}#32; subst_vars)" if indexed else ""
    # Two numbers of the model that it compares, as the machine has them.
    same_number = """
      | (exfalso; simp only [decide_eq_true_eq, ← UScalar.eq_equiv_bv_eq] at *; first | (subst_vars; bv_omega) | scalar_tac)""" if cased else ""
    if count:
        c, n_ = (f"s.get {r(reg)}" for reg in count)
        table_ = f"""
  table : ∀ j (h : {xi}.val + j < {slice_}.val.length),
    Entry s ({p} + BitVec.ofNat 32 ({stride} * j)) {slice_}.val[{xi}.val + j]""" if p else f"""
  table : ∀ j (h : j < {slice_}.val.length),
    Entry s (s.get {r(indexed['base'])} + BitVec.ofNat 32 ({stride} * j)) {slice_}.val[j]""" if indexed else ""
        progress = f"""  cnt : ({c}).toNat = {xi}.val
  len : ({n_}).toNat = {slice_}.val.length
  more : {xi}.val < {slice_}.val.length{table_}"""
        names = "hcnt, hlen, hmore" + (", htable" if p or indexed else "")
        counts = "first | bv_omega | scalar_tac"
        moves = f"""
         · intro j hj
           simp only [] at hj
           exact (htable (j + 1) (by scalar_tac)).of_word (fun a => by tidy) (by first | rfl | tidy)
             (by tidy; bv_omega) (getElem_congr_idx (by scalar_tac))""" if p else """
         · intro j hj
           exact (htable j hj).of_word (fun a => by tidy) (by first | rfl | tidy) (by tidy) rfl""" if indexed else ""
        close = f"""      try simp only [one_usize] at *
      have hi1 : i2.val = i.val + 1 := by scalar_tac
      first
      | (exfalso; omega)
      | (exfalso; bv_omega){same_number}
      | (first | (have harr : {n_} = {c} + 1#32 := by with_reducible assumption) | (have harr : {c} + 1#32 = {n_} := by with_reducible assumption)
         refine Leads.here (Or.inr ⟨by tidy, by wrote, ?_, by {counts}⟩)
         {left}value_holds)
      | (first | (have harr : ¬{n_} = {c} + 1#32 := by with_reducible assumption) | (have harr : ¬{c} + 1#32 = {n_} := by with_reducible assumption)
         refine Leads.here (Or.inl ⟨by is_loaded, by tidy, by wrote, {holes}, ?_, ?_, by {counts}{", ?_" if p or indexed else ""}@TABLE@⟩)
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
      | (refine Leads.here (Or.inr ⟨by tidy, by wrote, ?_, by scalar_tac⟩)
         {left}value_holds)
      | (refine Leads.here (Or.inl ⟨by is_loaded, by tidy, by wrote, {holes}, hcount, by scalar_tac, {", ".join(["?_"] * (2 + len(ones)))}{"".join(f", fun h => (h{a} h).of_word (fun a => by tidy) (by first | rfl | tidy) (by tidy) rfl" for a in alls)}@TABLE@⟩)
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
         refine Leads.here (Or.inr ⟨by tidy, by wrote, ?_, by scalar_tac⟩)
         {left}value_holds)
      | (have harr : ¬{p} + {stride}#32 = {end} := by with_reducible assumption
         have ⟨rest, two⟩ := Steps.step hrest (by omega) harr
         clear harr
         refine Leads.here (Or.inl ⟨by is_loaded, by tidy, by wrote, {holes}, ?_, by scalar_tac, ?_@TABLE@⟩)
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
    a_row = ttail = ""
    if table and table.get("length"):
        # As many rows as a register says: the row that the model reads is
        # the one at the number that the entry holds, at the place that the
        # code makes from it.
        tname, base, size = table["name"], f"s.get {r(table['base'])}", table["size"]
        ys = [f"hy_{n}" for n in range(len(rows))]
        made = re.sub(r"\bb\b", "b", re.sub(r"\bw\b", "w", table["place"]))
        rewrite = " | ".join(f"simp only [row_place _ _ _ hf{n}] at hy" for n in range(len(fields)))
        if loop.get("again"):
            # The row that the loop's value names: the place made from
            # the number in the register, which the walk knows.
            rewrite = "simp only [row_place] at hy"
        plain = [y for n, y in enumerate(ys) if (not told2 or n != told2[0]) and not loop.get("again")]
        opened2 = (f"\n       obtain ⟨st, hst2, {ys[told2[0]]}⟩ := hy.told"
                   f"\n       rcases st with {told2[2]} <;> simp only [hst2, Told2, BitVec.add_assoc, BitVec.reduceAdd] at {ys[told2[0]]} ⊢ <;> (try casesm* _ ∧ _)") if told2 else ""
        which = f"""
       have hy := hrow _ hb
       first | {rewrite} | skip
       have ⟨{', '.join(ys)}⟩ := hy{''.join(f'{nl}       try simp only [BitVec.add_assoc, BitVec.reduceAdd] at {y}' for y in plain)}{opened2}"""
        place_lemma = f"""/-- The place of a row, as the code makes it from the number it loaded. -/
theorem row_place (b w : Word) (n : Nat) (h : w.toNat = n) :
    b + BitVec.ofNat 32 ({size} * n) = {made} := by
  subst h; bv_omega
""" if not loop.get("again") else f"""/-- The place of a row, as the code makes it from the number of the row. -/
theorem row_place (b : Word) (n : Nat) :
    b + BitVec.ofNat 32 ({size} * n) = {re.sub(r"\bw\b", f"BitVec.ofNat 32 n", made)} := by
  bv_omega
"""
        told_lemma = f"""
theorem Row.told {{s : State}} {{p : Word}} {{t : {table['element']}}} (h : Row s p t) :
    ∃ x, t.{told2[1]} = x ∧ Told2 s.word p x := ⟨_, rfl, h.f{told2[0]}⟩
""" if told2 else ""
        a_row = f"""/-- One row of the table that the model reads at a place that an entry names. -/
structure Row (s : State) (p : Word) (t : {table['element']}) : Prop where
{nl.join(f"  {f} : {what}" for f, what in rows)}

theorem Row.of_word {{s u : State}} {{p q : Word}} {{t t' : {table['element']}}} (h : Row s p t)
    (hw : ∀ a, u.word a = s.word a) (hm : u.mem = s.mem) (ep : q = p) (et : t' = t) : Row u q t' := by
  subst ep et
  have e : u.word = s.word := funext hw
  exact ⟨{", ".join(f"by first | (rw [e]; exact h.{f}) | (rw [hm]; exact h.{f})" for f, _ in rows)}⟩
{kept_lemma("Row", table['element'], rows, told2, "Told2", 0, size)}{told_lemma}
{place_lemma}"""
        progress += (f"\n  rows : (s.get {r(table['length'])}).toNat = {tname}.val.length"
                     f"\n  row : ∀ k (h : k < {tname}.val.length), Row s ({base} + BitVec.ofNat 32 ({size} * k)) {tname}.val[k]")
        names += ", hrows, hrow"
        ttail = (", by first | (tidy; done) | (tidy; exact hrows) | exact hrows"
                 ", fun k hk => (hrow k hk).of_word (fun a => by tidy) (by first | rfl | tidy) (by tidy) rfl")
        close = close.replace("      | (exfalso; omega)\n", "      | (exfalso; omega)\n      | (exfalso; simp only [Slice.len_val, Slice.length] at *; bv_omega)\n", 1)
    elif table:
        tname, base = table["name"], f"s.get {r(table['base'])}"
        many = table["rows"]
        ys = [[f"hy{k}_{n}" for n in range(len(rows))] for k in range(many)]
        opens = ["skip" if not told2 else f"rcases hst2 : {tname}.val[{k}].{told2[1]} with {told2[2]} <;> simp only [hst2, Told2, BitVec.add_assoc, BitVec.reduceAdd] at {ys[k][told2[0]]} ⊢ <;> (try casesm* _ ∧ _)"
                 for k in range(many)]
        which = f"""
       rw [hrows] at hb
       rcases below hb with {" | ".join(f"hk{k}" for k in range(many))} <;> (first {" ".join(f"| simp only [hk{k}] at *" for k in range(many))}) <;> (try simp only [{", ".join(f"word_{k}" for k in range(many))}] at *) <;> first {" ".join(f"| (have := hk{k}; {opens[k]})" for k in range(many))}"""
        a_row = f"""/-- A place in the table is one of its rows. -/
theorem below {{n : Nat}} (h : n < {many}) : {" ∨ ".join(f"n = {k}" for k in range(many))} := by omega

{nl.join(f"theorem word_{k} (x : Word) : x.toNat = {k} ↔ x = {k}#32 := by constructor <;> intro h <;> bv_omega" for k in range(many))}

/-- One row of the table that the model reads at a place that an entry names. -/
structure Row (s : State) (p : Word) (t : {table['element']}) : Prop where
{nl.join(f"  {f} : {what}" for f, what in rows)}

theorem Row.of_word {{s u : State}} {{p q : Word}} {{t t' : {table['element']}}} (h : Row s p t)
    (hw : ∀ a, u.word a = s.word a) (hm : u.mem = s.mem) (ep : q = p) (et : t' = t) : Row u q t' := by
  subst ep et
  have e : u.word = s.word := funext hw
  exact ⟨{", ".join(f"by first | (rw [e]; exact h.{f}) | (rw [hm]; exact h.{f})" for f, _ in rows)}⟩
{kept_lemma("Row", table['element'], rows, told2, "Told2", 0, table['size'])}"""
        progress += f"\n  rows : {tname}.val.length = {many}"
        for k in range(many):
            progress += f"\n  row{k} : ∀ h : {k} < {tname}.val.length, Row s ({place(k * table['size']).replace('p', base, 1)}) {tname}.val[{k}]"
            known += f"\n  have ⟨{', '.join(ys[k])}⟩ := hrow{k} (by omega)"
            if loop.get("again"):
                # The place as the machine adds it up.
                known += f"\n  try simp only [BitVec.add_assoc, BitVec.reduceAdd] at {' '.join(ys[k])}"
        names += ", hrows" + "".join(f", hrow{k}" for k in range(many))
        ttail = ", hrows" + "".join(f", fun h => (hrow{k} h).of_word (fun a => by tidy) (by first | rfl | tidy) (by tidy) rfl" for k in range(many))
        # An entry that names no row of the table.
        close = close.replace("      | (exfalso; omega)\n", "      | (exfalso; omega)\n      | (exfalso; simp only [Slice.len_val, Slice.length] at *; bv_omega)\n", 1)
    # A loop inside: the machine goes to its first instruction, its
    # theorem takes it behind that loop, and the state there is the one
    # before with the registers written that the loop inside writes.
    inside, nested, more_imports = loop["inside"], "", ""
    if inside:
        inn = inside["loop"]
        way = inside.get("way") or proven_way(image, inside["name"])
        home = f"MC.Find.{image}.{inside['name']}"
        more_imports = f"import MC.Find.Nested\nimport {home}\n"
        from_, to_ = f"s.get {r(inside['source'])}", f"s.get {r(inn['end'])}"
        islice, istride = inn["slice"][0], inn["stride"]
        progress += f"""
  inner_more : 0 < {islice}.val.length
  inner_rest : Steps ({from_}) ({to_}) {istride} {islice}.val.length
  inner_table : ∀ j (h : j < {islice}.val.length),
    {home}.Entry s ({from_} + BitVec.ofNat 32 ({istride} * j)) {islice}.val[j]"""
        progress += "".join(f"\n  guard{n} : s.get {r(g)} ≠ 0#32" for n, g in enumerate(inside["guards"]))
        names += ", hin_more, hin_rest, hin_table" + "".join(f", hguard{n}" for n in range(len(inside["guards"])))
        ttail += (", hin_more, Steps.of_eq hin_rest (by tidy) (by tidy) rfl, fun j hj => (hin_table j hj).of_word (fun a => by tidy) (by first | rfl | tidy) (by tidy) rfl"
                  + ", by first | (tidy; done) | (tidy; with_reducible assumption)" * len(inside["guards"]))
        asked = len([x for x in inn["reads"] if x[2] != "table"]) + len(inn["fixed"])
        blanks = "_ " * (2 + len(inn["reads"]) + len(inn["values"]))
        closer = "first | rfl | (tidy; done) | (tidy; with_reducible assumption) | (tidy; bv_omega)"
        nested = f"""
    | (show Gen.Returns (Bind.bind ({inn['model']} {blanks.strip()}) _) _
       refine returns_from ?_ (fun _ h => h){to_load(7)}
       mstep
       walk_all {inn['head']:#x}#32
       subst_vars
       refine Leads.here ?_
       beta_reduce
       refine returns_through ({home}.loop _ {blanks}_ (Or.inl ⟨by is_loaded, by tidy, Wrote.none _ _, {", ".join(["?_"] * (4 + asked))}⟩)) fun b u hq => ?_
{"".join(f"       · {closer}{nl}" for _ in range(1 + asked))}       · exact Steps.of_eq hin_rest (by tidy) (by tidy) (by simp)
       · simpa using hin_more
       · intro j hj
         exact (hin_table j (by simpa using hj)).of_word (fun a => by tidy) (by first | rfl | tidy) (by tidy) (getElem_congr_idx (by simp))
       obtain ⟨hpcu, hwu, hvu⟩ := hq
       have hu := hwu.eq (by decide)
       simp only [List.foldl] at hu
       rw [hpcu] at hu
{"".join(f"       generalize u.get {r(reg)} = v{REG.index(reg)} at hu hvu{nl}" for reg in inn["wrote"])}       clear hwu hpcu
       subst hu)"""
    close = close.replace("@TABLE@", ttail)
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
    wrote_ = "Wrote [" + ", ".join(r(reg) for reg in loop["wrote"]) + "] s0 s"
    he = f"""
    have he := htable 0 (by omega){opened}
    simp only [Nat.mul_zero, Nat.add_zero, BitVec.add_zero, ↓reduceIte] at he
    obtain ⟨{", ".join(f"hf{n}" for n in range(len(fields)))}⟩ := he""" if p else f"""
    have he := htable i.val (by omega){opened}
    simp only [row_at _ _ _ hcnt, BitVec.add_assoc, BitVec.reduceAdd] at he
    obtain ⟨{", ".join(f"hf{n}" for n in range(len(fields)))}⟩ := he""" if indexed else opened
    an_entry = f"""/-- One entry, seen from the register that the loop moves. -/
structure Entry (s : State) (p : Word) (t : {element}) : Prop where
{nl.join(f"  {f} : {what}" for f, what in fields)}

theorem Entry.of_word {{s u : State}} {{p q : Word}} {{t t' : {element}}} (h : Entry s p t)
    (hw : ∀ a, u.word a = s.word a) (hm : u.mem = s.mem) (ep : q = p) (et : t' = t) : Entry u q t' := by
  subst ep et
  have e : u.word = s.word := funext hw
  exact ⟨{", ".join(f"by first | (rw [e]; exact h.{f}) | (rw [hm]; exact h.{f})" for f, _ in fields)}⟩
{kept_lemma("Entry", element, fields, told, "Told", loop["shift"], stride)}""" if p or indexed else ""
    if indexed:
        an_entry += f"""
/-- The place of an entry, as the code makes it from the counter. -/
theorem row_at (c b : Word) (n : Nat) (h : c.toNat = n) :
    b + BitVec.ofNat 32 ({stride} * n) = {indexed['place']} := by
  subst h; bv_omega
"""
    spans = [value_in[sum(x[3] for x in values[:n]):][:values[n][3]] for n in range(len(values))]
    wrote = (", ".join(f"`{v}` " + ("not kept" if regs[0] == "?" else f"in `{' and '.join(regs)}`") for (v, _, _, _), regs in zip(values, spans))
             if count else f"`{value}` in `{' and '.join(value_in)}`")
    return f"""import MC.Image.{image}
import MC.Find.Loop
{more_imports}
/-!
# The loop at {loop['head']:#x} against `{loop['model']}`

Written by `tools/find.py` for `{loop['source']}`: {wrote}, the entries
through `{moving}`{''.join(f', `{bare(v)}` in `{' and '.join(regs)}`' for v, _, _, regs in reads if regs)}.

Registers: {' '.join(registers)}
-/

open MC MC.Image.{image}
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.{image}.{name}

{nl.join(definitions)}
{an_entry}
{a_row}
/-- At the first instruction, with entries left. -/
structure Head (s0 : State) ({slice_} : Slice {element}) {read_args} (x : {xtype}) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = {head}
  wrote : {wrote_}
  value : {held_("x.1")}
{"".join(f"  {f} : {what}{nl}" for f, what in read_fields)}{progress}

/-- Behind the loop, with no entry left. The machine asks at the end of a
round whether one is left, the model at its beginning. -/
def Out (s0 : State) ({slice_} : Slice {element}) {qargs}(x : {xtype}) (s : State) : Prop :=
  s.pc = {leaves} ∧ {wrote_} ∧ ({also(held_("x.1"))}) ∧ {xi}.val = {slice_}.val.length

def R (s0 : State) ({slice_} : Slice {element}) {read_args} (x : {xtype}) (s : State) : Prop :=
  Head s0 {slice_} {read_names} x s ∨ Out s0 {slice_} {qnames}x s

/-- Behind the loop: the result in the registers, and of the state `s0`
that the loop began in the memory and every register that the loop does
not write. -/
def Q (s0 : State) {qargs}(r : {rtype}) (s : State) : Prop := s.pc = {leaves} ∧ {wrote_} ∧ ({also(held_("r"))})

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
{nested}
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
    show Leads _ (R s0 {slice_} {shown} ({'_, ' * len(values)}i2)){first_load}
    mstep
    walk_all {leaves}, {head}{f", {inside['loop']['head']:#x}#32" if inside else ""}
    all_goals (
      subst_vars{late}
      try simp only [ones_or, BitVec.zero_or, UScalar.lt_equiv, Nat.not_lt, bne_iff_ne, ne_eq,
        Decidable.not_not, UScalar.eq_equiv_bv_eq] at *
{close}
set_option maxRecDepth 8000 in
set_option maxHeartbeats {12800000 if cased else 3200000} in
theorem round (s0 : State) ({slice_} : Slice {element}) {read_args} : ∀ x s, R s0 {slice_} {read_names} x s →
    Gen.Returns ({loop['model']}.body {loop['applied']} {' '.join(in_x)} {xi}) (Goes (R s0 {slice_} {read_names}) (Q s0 {qnames.strip()}) s) := by
  rintro ⟨{', '.join(vnames)}, i⟩ s (h | ⟨hpc, hwrote, hl, hi⟩)
  · obtain ⟨hload, hpc, hwrote, hl, {"".join(f"h{f}, " for f, _ in read_fields)}{names}⟩ := h{he}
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
    exact Gen.Returns.ok_iff.mpr (Leads.here ⟨hpc, hwrote, hl⟩)

/-- The loop: where the model's loop returns a value, the machine arrives
behind the loop with what this file says of that value in the registers,
and has written nothing else. -/
theorem loop ({slice_} : Slice {element}) {read_args} {' '.join(f"({v} : {k})" for v, k, _, _ in values)} (i : Usize) (s0 s : State)
    (h : R s0 {slice_} {read_names} ({', '.join(vnames)}, i) s) :
    Gen.Returns ({loop['model']} {loop['applied']} {' '.join(vnames)} i) fun r => Leads s (Q s0 {qnames}r) :=
  loop_leads _ (R s0 {slice_} {read_names}) (Q s0 {qnames.strip()}) (fun ⟨a, b⟩ s h => round s0 {slice_} {read_names} (a, b) s h) ({', '.join(vnames)}, i) s h

#print axioms loop

end MC.Find.{image}.{name}
"""


def main():
    image, program, table = sys.argv[1:4]
    only = sys.argv[4:]
    rows = json.loads(pathlib.Path(table).read_text())
    loops = describe(program, enter.SYMBOL, rows)
    failed, lines = False, []
    # A loop with a loop inside uses the theorem of that loop: it comes last.
    order = sorted(loops, key=lambda name: not isinstance(loops[name], tuple) and bool(loops[name]["inside"]))
    for name in order:
        loop = loops[name]
        if only and name not in only:
            continue
        if isinstance(loop, tuple):
            head, source, why = loop
            lines.append(f"| {head:#x} | `{source}` | | | | {why} |")
            continue
        module = f"MC/Find/{image}/{name}"
        if loop["inside"]:
            inner = HERE / f"lean/MC/Find/{image}/{loop['inside']['name']}.lean"
            if not inner.exists():
                lines.append(f"| {loop['head']:#x} | `{loop['source']}` | | | | the loop inside it has no theorem |")
                failed = True
                continue
            # What the trials import has to be compiled.
            subprocess.run([HERE / "check.sh", f"MC/Find/{image}/{loop['inside']['name']}"], check=True, capture_output=True)

        try:
            text(image, name, loop, *loop["ways"][0])
        except ValueError as why:
            lines.append(f"| {loop['head']:#x} | `{loop['source']}` | | | | {why} |")
            continue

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
    print("\n".join(sorted(lines)))
    sys.exit(failed)


if __name__ == "__main__":
    main()
