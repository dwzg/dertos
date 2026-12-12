"""A function of the model that the image has as a function of its own,
from its first instruction to its return.

`tools/chain.py` follows the code between the stretches of a function that
the compiler put into its caller. Where the function stands alone, this
tool says what its caller sees: the arguments where the debug information
puts them at the first instruction (a part that it does not give is
looked for in the words of the caller's stack that the code reads), a
frame below the stack pointer, the result in the memory whose address the
caller gives, in the layout of the debug information, and the registers
that the code saves loaded back.

    whole.py <Image> <program> <function> [<argument>=<value> ...]

`<argument>=<value>` picks the arm of a `match` on an argument. Where the
model calls a function with a loop over a table that may be empty, the
proof takes both cases: the loop's theorem where the table has entries,
and the code that passes the loop by where it has none. Which stretch is
the one of each call is searched where several fit: Lean is the judge.
"""
import itertools
import os
import pathlib
import re
import subprocess
import sys

import chain
import enter
import find
import hints
import outline
import trial

HERE = enter.HERE
REG = enter.REG
LIMIT = 40      # instructions from a stretch to the next
SAVED = {8, 9, *range(18, 28)}      # s0 to s11: a called function keeps them


def short(function):
    return function.split(".")[-1]


def mangled(function):
    """The end of the symbol of a function of the core."""
    return "".join(f"{len(p)}{p}" for p in function.split("."))


def pieces(die, code):
    """Where the debug information puts a variable at the first
    instruction: the register of each part, from its first byte on, with
    the size of the part (`None`: the whole). A part that it gives only
    further on counts where no instruction before writes its register."""
    entry, found = code[0][0], {}
    for line in die.attrs.get("DW_AT_location", "").split("\n"):
        m = re.match(r"\(?(?:0x[0-9a-f]+: )?\[0x([0-9a-f]+), 0x([0-9a-f]+)\): (.*)", line.strip())
        if not m:
            continue
        lo = int(m.group(1), 16)
        before = {outline.written(op, args) for a, op, args in code if entry <= a < lo}
        at, reg, here = 0, None, []
        for op, arg in re.findall(r"DW_OP_(\w+)(?: X\d+)?(?: (0x[0-9a-f]+))?", m.group(3)):
            if re.fullmatch(r"reg\d+", op):
                reg = int(op[3:])
            elif op == "piece":
                here.append((at, int(arg, 16), reg))
                at += int(arg, 16)
                reg = None
        if not here and reg is not None:
            here = [(0, None, reg)]
        if lo == entry or all(r is None or REG[r] not in before for _, _, r in here):
            for at_, n, r in here:
                if r is not None and lo <= entry or r is not None and at_ not in found:
                    found.setdefault(at_, (n, r))
    out, at = [], 0
    for at_ in sorted(found):
        if at_ > at:
            out.append((at_ - at, None))
        out.append(found[at_])
        at = at_ + (found[at_][0] or 4)
    return out


def constants(die):
    """The parts of a variable that the debug information gives as a
    constant everywhere: their values by where they begin."""
    found = None
    for line in die.attrs.get("DW_AT_location", "").split("\n"):
        m = re.match(r"\(?(?:0x[0-9a-f]+: )?\[0x[0-9a-f]+, 0x[0-9a-f]+\): (.*)", line.strip())
        if not m:
            continue
        here, at, ops = {}, 0, []
        for op in re.findall(r"DW_OP_\w+(?: [^,)]+)?", m.group(1)):
            if op.startswith("DW_OP_piece "):
                c = re.fullmatch(r"DW_OP_(?:lit(\d+)|constu (0x[0-9a-f]+))", ops[0]) if len(ops) == 2 and ops[1] == "DW_OP_stack_value" else None
                if c:
                    here[at] = int(c.group(1)) if c.group(1) else int(c.group(2), 16)
                at += int(op.split()[1], 16)
                ops = []
            else:
                ops.append(op)
        found = here if found is None else {k: v for k, v in found.items() if here.get(k) == v}
    return found or {}


def words(parts, size):
    """The register of each word of a value of `size` bytes, `None` for a
    word that is not given."""
    out = []
    for n, reg in parts:
        out += [reg] + [None] * ((n or 4) // 4 - 1)
    return (out + [None] * (size // 4))[: max(size // 4, 1)]


def header(function):
    """The arguments of a function of the model with their types, and the
    type of its result, as the model writes them."""
    whole = enter.MODEL.read_text()
    at = max(whole.find(f"\ndef {function}\n"), whole.find(f"\ndef {function} "))
    head = whole[at:].partition(":= do\n")[0]
    params = [(n, " ".join(t.split())) for group, t in re.findall(r"\(([^():]+) : ((?:[^()]|\([^()]*\))+)\)", head)
              for n in group.split()]
    return dict(params), " ".join(re.search(r"Result (.*?)\s*$", head.strip(), re.S).group(1).split())


SIZE = {"Std.U64": 8, "U64": 8, "Std.Usize": 4, "Usize": 4, "Std.U32": 4, "U32": 4, "Bool": 4}


class Whole:
    """The function, its stretches, and the code around them."""

    def __init__(self, image, program, function, picked):
        self.image, self.function, self.picked = image, function, picked
        name, code = outline.function(program, enter.SYMBOL)
        # A function that the compiler put into its caller: from its first
        # stretch to where the caller goes on, which its result decides.
        self.inline = not name.endswith(mangled(function))
        self.name = short(function).capitalize() + "".join(
            w.capitalize() for v in picked.values() for w in re.findall(r"[A-Za-z]+", v) if w != "none")
        self.code = code
        self.entry = code[0][0]
        self.at = {a: (op, args) for a, op, args in code}
        self.after = {a: b for (a, _, _), (b, _, _) in zip(code, code[1:])}
        if self.inline:
            self.frame, self.saved, self.ret, self.frame_at = 0, {}, None, 0
        else:
            self.frame, self.saved = self.prologue()
            self.frame_at = -self.frame
            self.ret = next(a for a, op, args in code if (op, args) in (("jr", "ra"), ("ret", "")))
        self.ends = {}
        # Calls of a panic: the model's step that fails there does not return.
        self.panics = {a for a, op, args in code if op == "auipc" and self.at.get(self.after.get(a), ("", ""))[0] == "jalr"
                       and "panic" in self.at[self.after[a]][1]}
        every = []
        for n in sorted(p.stem for p in (HERE / f"lean/MC/Find/{image}/Before").glob("*.lean") if p.stem != "Try"):
            try:
                every.append(chain.Stretch(image, n))
            except (ValueError, AttributeError):
                pass
        self.every = every
        self.starts = {s.start for s in every}
        self.params, self.rtype, self.tree, self.given = chain.model(function, picked, {s.function for s in every})
        self.calls, self.leaves = [], []
        self.number(self.tree)
        # The stretches that can be the calls', each reached from the one before.
        options = []
        for k, (_, _, f, _, _) in enumerate(self.calls):
            fits = [s for s in every if s.function == f]
            if not fits:
                raise ValueError(f"no stretch for `{f}`")
            options.append(fits)
        self.choices = [c for c in itertools.product(*options)
                        if (self.inline or self.reach(self.entry, c[0].start)) and all(self.reach(a.exit, b.start) for a, b in zip(c, c[1:]))]
        if not self.choices:
            raise ValueError("no stretches in a row that the code goes through")
        if self.inline:
            firsts = {c[0].start for c in self.choices}
            if len(firsts) != 1:
                raise ValueError("the first stretch is not one")
            self.entry = firsts.pop()
        self.debug(program)

    def prologue(self):
        """The size of the frame, and the registers saved in it with their
        places, from the instructions at the entry."""
        op, args = self.at[self.entry]
        m = re.fullmatch(r"(?:sp,)?sp,(-\d+)", args) if op in ("addi", "addi16sp") else None
        if not m:
            raise ValueError("the function makes no frame at its entry")
        size, saved, a = -int(m.group(1)), {}, self.after[self.entry]
        while True:
            op, args = self.at[a]
            m = re.fullmatch(r"(\w+),(\d+)\(sp\)", args)
            if op not in ("sw", "swsp") or not m:
                break
            saved[REG.index(m.group(1))] = int(m.group(2))
            a = self.after[a]
        return size, saved

    def debug(self, program):
        """The places of the arguments and the layout of the result."""
        dies = hints.dies(program)
        model_text = re.sub(r"\(Option\n +", "(Option ", enter.MODEL.read_text())
        own = lambda d: dies[d.origin()] if d.origin() in dies else d
        if self.inline:
            # The copy in the caller whose code the stretches are, and where
            # it ends: what the debug information gives it, from the first
            # stretch on.
            marks = [x for s in self.choices[0] for x in (s.start, s.exit)]
            sub = next((d for d in dies.values() if d.tag == "DW_TAG_inlined_subroutine"
                        and (d.name() or "").endswith(mangled(self.function)) and any(map(d.covers, marks))), None)
            if sub is None:
                raise ValueError("the debug information has no copy of the function here")
            self.hull = (min(self.entry, *(a for a, _ in sub.ranges())), max(b for _, b in sub.ranges()))
            self.ends = self.places_after()
            # The words of the caller's stack that the code stores to.
            offs = self.stack_stores(self.choices[0])
            if offs:
                self.frame_at, self.frame = min(offs), max(offs) + 4 - min(offs)
            # Words stored next to each other are one area.
            self.stored = []
            for o in sorted(offs):
                if self.stored and self.stored[-1][0] + self.stored[-1][1] == o:
                    self.stored[-1] = (self.stored[-1][0], self.stored[-1][1] + 4)
                else:
                    self.stored.append((o, 4))
            code = [c for c in self.code if c[0] >= self.entry]
        else:
            sub = next(d for d in dies.values() if d.tag == "DW_TAG_subprogram"
                       and d.attrs.get("DW_AT_low_pc") == f"0x{self.entry:08x}")
            code = self.code
        self.places = {p.name(): pieces(p, code) for p in sub.children if p.tag == "DW_TAG_formal_parameter"}
        self.constants = {p.name(): constants(p) for p in sub.children if p.tag == "DW_TAG_formal_parameter"}
        layout = find.Layout(dies, model_text)
        whole = layout.of(own(sub))
        self.size = int(whole.attrs["DW_AT_byte_size"], 16)
        kinds_, rtype = header(self.function)
        # A result of at most two words is in registers, said as the loops'
        # theorems say their values.
        self.in_regs = None
        if self.inline:
            if chain.bare(rtype) != "Bool" or len(self.ends) != 2:
                raise ValueError("a function put into its caller whose result is not where the caller goes")
            self.in_regs = "place"
        elif self.size <= 8:
            form = find.HELD.get(chain.bare(rtype))
            if not form or form[0] not in find.FORM:
                raise ValueError("a result in registers of a form that is not read")
            self.in_regs = find.held(form[0], ["a0", "a1"][:form[1]], "r")
        kinds = [chain.bare(k) for k in chain.split(chain.bare(rtype), " × ")]
        self.told = []
        for member, kind in zip([] if self.in_regs else (c for c in whole.children if c.tag == "DW_TAG_member"), kinds):
            arms = layout.arms(layout.of(member), kind, int(member.attrs["DW_AT_data_member_location"], 16))
            if arms is None:
                raise ValueError(f"the layout of `{kind}` is not read")
            self.told.append((kind, arms))
        # The arms of an argument that is picked.
        self.arm_lines = []
        for n, value in self.picked.items():
            d = next(p for p in sub.children if p.tag == "DW_TAG_formal_parameter" and p.name() == n)
            arms = layout.arms(layout.of(own(d)), kinds_[n], 0)
            ws = words(self.places[n], 4 * 8)
            arm = next(a for a in arms if a[0].split()[0] == "." + value.split()[0])
            if kinds_[n].startswith("Option") and ws[0] is None and len(ws) > 1 and ws[1] is not None:
                # Whether the value is there has no place of its own: the
                # caller made it of the number, which has one value that
                # means none, the one that the code compares it with.
                c = self.sentinel(ws[1])
                self.arm_lines.append(f"s.get {ws[1]}#5 {'=' if value == 'none' else '≠'} {c}#32")
            for line in arm[2]:
                at = [int(g or 0) for g in re.findall(r"w \(p(?: \+ (\d+)#32)?\)", line)]
                if any(k // 4 >= len(ws) or ws[k // 4] is None for k in at):
                    continue
                line = re.sub(r"w \(p(?: \+ (\d+)#32)?\)", lambda g: f"s.get {ws[int(g.group(1) or 0) // 4]}#5", line)
                if len(arm[0].split()) > 1:
                    line = re.sub(rf"(?<![\w.]){arm[0].split()[1]}(?!\w)", value.split()[1], line)
                self.arm_lines.append(line)

    def places_after(self):
        """For a function put into its caller whose result is a truth value:
        for each value the place where the caller goes on. The ways from the
        stretches that do not lead to the next one leave the function's code;
        the two places are the first pair that every such way passes and
        from which the ways do not meet again."""
        lo, hi = self.hull
        starts = {s.start for s in self.choices[0]}
        paths = []

        def go(a, way, out):
            if a in starts and way:
                return      # on to the next stretch: not a way to an end
            if a not in self.at or a in self.panics or out >= 12 or len(way) >= 3 * LIMIT:
                paths.append(way)
                return
            way = way + [a]
            out += not lo <= a < hi
            op, args = self.at[a]
            if op == "j":
                go(outline.target(args), way, out)
            elif op in outline.BRANCH:
                go(outline.target(args), way, out)
                go(self.after[a], way, out)
            elif op in ("jal", "jalr", "jr", "ret", "mret", "ecall", "ebreak") or a not in self.after:
                paths.append(way)
            else:
                go(self.after[a], way, out)

        for s in self.choices[0]:
            go(s.exit, [], 0)
        outs = [[a for a in way if not lo <= a < hi] for way in paths]
        places = sorted({a for o in outs for a in o})

        def onward(p):
            return {a for o in outs if p in o for a in o[o.index(p) + 1:]}

        found = []
        for p, q in itertools.combinations(places, 2):
            if not all(p in o or q in o for o in outs):
                continue
            if p in onward(q) or q in onward(p) or onward(p) & onward(q):
                continue
            depth = sum(min(o.index(x) for x in (p, q) if x in o) for o in outs)
            found.append((depth, p, q))
        if not found:
            return {}
        _, p, q = min(found)
        # Which is which: the way out behind the first stretch, where the
        # model returns a value without a further call.
        early = [o for way, o in zip(paths, outs) if way and way[0] == self.choices[0][0].exit and o]
        first = {p if p in o else q for o in early}
        value = None
        node = chain.skip(self.calls[0][4]) if self.calls else None
        if node and node[0] == "if":
            leaves = [chain.skip(b) for b in node[2:4] if chain.skip(b)[0] == "leaf"]
            value = leaves[0][1] if len(leaves) == 1 and leaves[0][1] in ("true", "false") else None
        if len(first) != 1 or value is None:
            return {}
        a = first.pop()
        return {value: a, ("false" if value == "true" else "true"): q if a == p else p}

    def sentinel(self, reg):
        """The constant that the code compares a register with."""
        held, found = {}, set()
        for a, op, args in self.code:
            if not self.hull[0] <= a < max(self.hull[1], *self.ends.values()):
                continue
            parts = [x.strip() for x in args.split("#")[0].split(",")]
            if op in ("jal", "jalr"):
                held.clear()        # a call leaves no register known
            elif op == "li":
                held[parts[0]] = int(parts[1], 0) % 2 ** 32
            elif op in ("beq", "bne") and REG[reg] in parts[:2]:
                other = parts[1] if parts[0] == REG[reg] else parts[0]
                if other in held:
                    found.add(held[other])
            elif (r := outline.written(op, args)):
                held.pop(r, None)
        if len(found) != 1:
            raise ValueError(f"which value of `{REG[reg]}` means none is not one")
        return found.pop()

    def number(self, node):
        if node[0] == "pure":
            self.number(node[4])
        elif node[0] == "call":
            self.calls.append(node)
            self.number(node[4])
        elif node[0] == "if":
            self.number(node[2])
            self.number(node[3])
        elif node[0] == "match":
            for _, sub in node[2]:
                self.number(sub)
        else:
            self.leaves.append(node)

    def ways(self, start, ends):
        """The ways of at most `LIMIT` instructions from `start` to one of
        `ends`, through no other stretch and no call of a panic."""
        found = []

        def go(a, way):
            if a in ends and way:
                found.append(way)
                return
            if len(way) >= LIMIT or a not in self.at or (way and a in self.starts) or a in self.panics:
                return
            op, args = self.at[a]
            way = way + [(a, op, args)]
            if op == "j":
                go(outline.target(args), way)
            elif op in outline.BRANCH:
                go(outline.target(args), way)
                go(self.after[a], way)
            elif op not in ("jal", "jalr", "jr", "ret", "mret", "ecall", "ebreak") and a in self.after:
                go(self.after[a], way)

        go(start, [])
        return found

    def reach(self, start, end):
        return bool(self.ways(start, {end}))

    def wrote(self, start, ends):
        """The registers that the ways from `start` to `ends` write."""
        regs = set()
        for way in self.ways(start, set(ends)):
            for _, op, args in way:
                if (r := outline.written(op, args)):
                    regs.add(REG.index(r))
        return regs

    def values(self, start, end):
        """What the straight code from `start` to `end` leaves in the
        registers it writes, as terms of the state at `start`, where every
        way leaves the same and no load is involved."""
        found = None
        for way in self.ways(start, {end}):
            v, lost = enter.Values(), set()
            for _, op, args in way:
                r_ = outline.written(op, args)
                if not v.step(op, args) and r_:
                    lost.add(r_)
                elif r_:
                    lost.discard(r_)
            here = {REG.index(n): v.term(x) for n, x in v.held.items() if n not in lost}
            found = here if found is None else {g: x for g, x in found.items() if here.get(g) == x}
        return found or {}

    def stack_stores(self, st):
        """Where the code (but the stretches) stores words, by their distance
        from the stack pointer."""
        out = set()
        for a in self.walked(st)[1]:
            op, args = self.at[a]
            if op in outline.STORE:
                m = re.fullmatch(r"\w+,(-?\d+)\(sp\)", args.split("#")[0].strip())
                if op not in ("sw", "swsp") or not m:
                    raise ValueError(f"a store at {a:#x} that is not followed")
                out.add(int(m.group(1)))
        return out

    def written(self, st):
        """The registers that the code from the entry to the return writes,
        through the stretches `st` and no other."""
        return self.walked(st)[0]

    def walked(self, st):
        """The registers written and the instructions run, but those of the
        stretches."""
        mine = {s.start: s for s in st}
        regs, seen, todo = set(), set(), [self.entry]
        while todo:
            a = todo.pop()
            if a in seen or a not in self.at or a in self.panics or (a in self.starts and a not in mine) or a in self.ends.values():
                continue
            seen.add(a)
            if a in mine:
                regs |= mine[a].wrote
                todo.append(mine[a].exit)
                continue
            op, args = self.at[a]
            if (r := outline.written(op, args)):
                regs.add(REG.index(r))
            if op == "j":
                todo.append(outline.target(args))
            elif op in outline.BRANCH:
                todo += [outline.target(args), self.after[a]]
            elif op not in ("jr", "ret", "jal", "jalr") and a in self.after:
                todo.append(self.after[a])
        regs.discard(0)
        return regs, seen - set(mine)

    def stack_words(self):
        """The words of the caller's stack that the code reads, as places
        from the stack pointer at the entry."""
        out = []
        for _, op, args in self.code:
            m = re.fullmatch(r"\w+,(\d+)\(sp\)", args)
            if op in ("lw", "lwsp") and m and int(m.group(1)) >= self.frame:
                out.append(int(m.group(1)) - self.frame)
        return sorted(set(out))

    def candidates(self, name, kind):
        """The ways to say where an argument is at the entry."""
        ws = words(self.places.get(name, []), SIZE.get(kind, 4))
        options = [[f"s.get {w}#5"] if w is not None else
                   [f"s.word (s.get 2#5{'' if o == 0 else f' + {o}#32'})" for o in self.stack_words()] for w in ws]
        return list(itertools.product(*options))

    def text(self, choice, wide_way, free=(), wrong=False):
        """The Lean file for one choice of stretches and of places of the
        arguments of two words."""
        image, st = self.image, list(choice)
        nl = "\n"
        frame = f"s.get 2#5 + {self.frame_at % 2 ** 32}#32" if self.frame_at else "s.get 2#5"
        frame0 = f"s0.get 2#5 + {self.frame_at % 2 ** 32}#32" if self.frame_at else "s0.get 2#5"
        bare = self.inline and not self.frame      # no area at all
        # A function put into its caller that stores to words of the
        # caller's stack apart from each other: what it wrote is said of
        # those words, and of their hull where a lemma asks for one area.
        split = self.inline and len(getattr(self, "stored", [])) > 1
        place_ = lambda u, o: f"{u}.get 2#5 + {o % 2 ** 32}#32" if o else f"{u}.get 2#5"
        stored = "[" + ", ".join(f"({place_('s', o)}, {n_})" for o, n_ in getattr(self, "stored", [])) + "]"
        stored0 = "[" + ", ".join(f"({place_('s0', o)}, {n_})" for o, n_ in getattr(self, "stored", [])) + "]"
        wrote = lambda u: f"WroteAll {mlist} {stored} s {u}" if split else f"WroteIn {mlist} ({frame}) {self.frame} s {u}"
        since = lambda hc_: f"(WroteAll.within (by wrote_since_all {hc_}) hin)" if split else f"(by wrote_since {hc_})"
        # Facts that the prologue makes and every later state keeps.
        start_facts = [("get", 2, "s.get 2#5")] if self.inline else [("get", 2, frame)] + [
            ("word", f"s.get 2#5 + {(off - self.frame) % 2 ** 32}#32", f"s.get {r}#5") for r, off in sorted(self.saved.items())]
        bound = {v for _, pattern, _, _, _ in self.calls for v in pattern} | {n[2] for n in self.every_pure(self.tree)}
        # What the stretches ask for that the code does not make: lines of Before.
        args, lines, alias, tables = [], [], {}, []
        link_writes = [self.wrote(self.entry if j == 0 else st[j - 1].exit, {st[j].start}) for j in range(len(st))]
        # What the code before an earlier stretch's loop sets and nothing
        # writes after it, a later stretch's field says of the entry.
        used_left = {}

        def lefted(text_, m):
            for reg in sorted({int(g) for g in re.findall(r"\bs\.get (\d+)#5", text_)}):
                for j in range(m - 1, -1, -1):
                    if reg in link_writes[j + 1] or any(reg in x for x in link_writes[j + 1:m + 1]) or any(reg in st[i].wrote for i in range(j + 1, m)):
                        break
                    expr = self.left(st[j]).get(reg)
                    if expr is None:
                        continue
                    gs = {int(g) for g in re.findall(r"\bs0\.get (\d+)#5", expr)}
                    if any(g in x for g in gs for x in link_writes[:j + 1]) or any(g in st[i].wrote for g in gs for i in range(j)):
                        break
                    expr = re.sub(r"\bs0\.", "s.", expr)
                    used_left.setdefault(j, {})[reg] = expr
                    text_ = re.sub(rf"\bs\.get {reg}#5", f"({expr})", text_)
                    break
            return text_

        # In a function put into its caller, the code between two stretches
        # may set a register that a later stretch reads (an address loaded
        # from the caller's stack): what it sets, said of the first state,
        # where nothing before has written what it is made of.
        linked_words = []

        def linked(text_, m):
            if not self.inline or m == 0:
                return text_
            vals = None
            for reg in sorted({int(g) for g in re.findall(r"\bs\.get (\d+)#5", text_)} & link_writes[m]):
                vals = self.values(st[m - 1].exit, st[m].start) if vals is None else vals
                expr = vals.get(reg)
                if expr is None:
                    continue
                gs = {int(g) for g in re.findall(r"\bs\.get (\d+)#5", expr)}
                if any(g in link_writes[i] or g in st[i].wrote for g in gs for i in range(m)):
                    continue
                for w in re.findall(r"s\.word \(([^()]*)\)", expr):
                    if w not in linked_words:
                        linked_words.append(w)
                text_ = re.sub(rf"\bs\.get {reg}#5", f"({expr})", text_)
            return text_

        for k, (s, (_, _, _, given, _)) in enumerate(zip(st, self.calls)):
            names = {b: e for b, e in zip(s.given, given) if b in s.names}
            if sorted(names) != sorted(s.names):
                raise ValueError(f"the arguments of `{s.name}` are not all arguments of the model's function")
            args.append([names[b] for b in s.names])
            for f, field in s.fields:
                new = linked(lefted(chain.named(field, names), k), k)
                new = re.sub(r"(?<![\w.])(Entry|Row)\b", rf"{s.name}.\1", new)
                new = re.sub(r"\(Slice\.len (\w+)\)\.val", r"\1.val.length", new)
                mine = f"{s.name.lower()}_{f}"
                if f == "more" and s.guard:
                    alias[(k, f)] = "guard"
                elif any(re.search(rf"(?<![\w.]){re.escape(v)}(?!\w)", new) for v in bound) or mine in free \
                        or not re.search(r"\bs\.", new) and not any(re.search(rf"(?<![\w.]){re.escape(v)}(?!\w)", new) for v, _ in self.params):
                    # Of no argument and not of the machine: proven, not assumed.
                    alias[(k, f)] = None
                elif new in [t for _, t in lines]:
                    alias[(k, f)] = next(n for n, t in lines if t == new)
                else:
                    alias[(k, f)] = mine
                    lines.append((mine, new))
                    if m := re.search(r"(?:MC\.Find\.(\w+)\.)?(\w+)\.(Entry|Row) s \((.*)\) \S+\.val\[", new):
                        tables.append((mine, s, (m.group(1) or self.image, m.group(2)), m.group(3), m.group(4), new))
        # A field of a later stretch whose registers the code sets before an
        # earlier stretch and does not write again: proven where they are set.
        bound_before = {}

        def binds(node, acc):
            if node[0] == "pure":
                binds(node[4], acc | {node[2]})
            elif node[0] == "call":
                bound_before[self.calls.index(node)] = acc
                binds(node[4], acc | set(node[1]))
            elif node[0] == "if":
                binds(node[2], acc)
                binds(node[3], acc)
            elif node[0] == "match":
                for pattern, sub in node[2]:
                    binds(sub, acc | set(pattern.split()[1:]))

        binds(self.tree, set())
        carry_from = {}
        for m, s in enumerate(st):
            names_m = {b: e for b, e in zip(s.given, self.calls[m][3]) if b in s.names}
            for f, field in s.fields:
                if alias.get((m, f)) == "guard" or f in ("more",):
                    continue
                new = chain.named(field, names_m)
                regs_ = {int(g) for g in re.findall(r"\bs\.get (\d+)#5", new)}
                if not regs_ or re.search(r"Entry|Row|Steps", new):
                    continue
                last = None
                for j in range(m + 1):
                    if link_writes[j] & regs_:
                        last = j
                    if j < m and st[j].wrote & regs_:
                        last = None
                used_ = {v for v in bound if re.search(rf"(?<![\w.]){re.escape(v)}(?!\w)", new)}
                if last is not None and last < m and used_ <= bound_before[last]:
                    carry_from[(m, f)] = last
                    # Not a line of Before then: proven where it is made.
                    if alias[(m, f)] is not None and sum(v == alias[(m, f)] for v in alias.values()) == 1:
                        lines[:] = [(n, t) for n, t in lines if n != alias[(m, f)]]
                    alias[(m, f)] = None
        # Where each table lies, apart from the frame.
        aparts = []
        for mine, s, stretch, kind, place, line in tables:
            if bare:
                # Nothing is stored: one entry, or entries numbered by `j`.
                alias[("apart", mine)] = ("bare", "one" if re.match(r"∀ h : \d+ < ", line) else "row")
                continue
            shift, stride = self.kept_of(stretch, kind)

            def shifted(base):
                if not shift:
                    return base
                b = re.fullmatch(r"(s\.get \d+#5) \+ (\d+)#32", base) or (
                    re.fullmatch(r"(.*) \+ (\d+)#32", base) if self.inline else None)
                if b and int(b.group(2)) == shift:
                    return b.group(1)
                if b and self.inline and int(b.group(2)) > shift:
                    return f"{b.group(1)} + {int(b.group(2)) - shift}#32"
                return f"({base} - {shift}#32)"

            def apart(text_, k=""):
                if text_ not in [t for _, t in aparts]:
                    aparts.append((f"apart_{mine}{k}", text_))
                return next(a for a, t in aparts if t == text_)

            m = re.fullmatch(r"(.*) \+ BitVec\.ofNat 32 \((\d+) \* (\w+)\)", place)
            n = re.search(r"∀ (\w+) \(h : (?:0 \+ )?\w+ < (\S+)\)", line)
            two = re.fullmatch(r"if (\w+) = 0 then (.*) else (.*)", place)
            if m and n and int(m.group(2)) == stride:
                # Entries one after another.
                base = shifted(chain.bare(m.group(1)))
                alias[("apart", mine)] = ("row", [apart(f"Apart ({base}) ({stride} * {n.group(2)}) ({frame}) {self.frame}")])
            elif two and n:
                # The first entry at one place, the others at another.
                alias[("apart", mine)] = ("two", [apart(f"Apart ({shifted(chain.bare(b))}) {stride} ({frame}) {self.frame}", k)
                                                   for k, b in enumerate(two.groups()[1:])])
            elif re.match(r"∀ h : \d+ < ", line) and "BitVec.ofNat" not in place and " if " not in place:
                # One entry.
                alias[("apart", mine)] = ("one", [apart(f"Apart ({shifted(chain.bare(place))}) {stride} ({frame}) {self.frame}")])
            else:
                raise ValueError(f"the place of the entries of `{mine}` is not read")
        # The code of a called function lies apart from the frame too.
        for mine, text_ in lines:
            if (c := re.fullmatch(r"Loaded s\.mem (\S+)\.entry (\S+)\.code", text_)) and bare:
                alias[("loaded", mine)] = None
            elif c:
                aparts.append((f"apart_{mine}", f"Apart {c.group(1)}.entry {c.group(1)}.code.size ({frame}) {self.frame}"))
                alias[("loaded", mine)] = f"apart_{mine}"
        # The arguments: the arm picked, the lengths of tables that may be
        # empty, and those that the model uses outside the stretches.
        given_lines = list(self.arm_lines)
        types = dict(self.params)
        for s in st:
            if s.guard:
                ws = words(self.places.get(s.guard, []), 8)
                fixed = self.constants.get(s.guard, {}).get(4)
                if fixed is not None:
                    line = f"{s.guard}.val.length = {fixed}"
                elif len(ws) < 2 or ws[1] is None:
                    raise ValueError(f"the length of `{s.guard}` is not in a register")
                else:
                    line = f"(s.get {ws[1]}#5).toNat = {s.guard}.val.length"
                if line not in given_lines:
                    given_lines.append(line)
        used = " ".join(" ".join(n[3][1]) if n[1] == "spec" else f"{n[3][0]} {n[3][2]}" for n in self.every_pure(self.tree))
        for (n, t), places in zip(self.widen(), wide_way):
            if t.endswith("U64"):
                given_lines.append(f"wide ({places[0]}) ({places[1]}) = {n}.val")
            else:
                given_lines.append(f"({places[0]}).toNat = {n}.val")
        given_lines = [(f"given_{k}", t) for k, t in enumerate(given_lines)]
        # A field that says what an argument already says is that line.
        for n, t in [(n, t) for n, t in lines if t in [g for _, g in given_lines]]:
            g = next(m for m, u in given_lines if u == t)
            alias.update({key: g for key, v in alias.items() if v == n})
            lines.remove((n, t))
        # Registers.
        mid = self.written(st)
        back = sorted(mid - {2} - set(self.saved))
        mlist = "[" + ", ".join(f"{r}#5" for r in sorted(mid if self.inline else mid | {2} | set(self.saved))) + "]"
        blist = "[" + ", ".join(f"{r}#5" for r in back) + "]"
        # And the return address and the place of the result, which the
        # end uses.
        keep = sorted(({int(g) for _, t in lines + given_lines for g in re.findall(r"s\.get (\d+)#5", t)} | {1, 10}) - {2})
        haves = [f"h.{n}" for n, t in lines + given_lines if not re.search(r"∀|Steps|Entry|Row|Loaded|\.pc", t)]
        number = lambda: "(" + "".join(f"have := {x}; " for x in haves) + "first | bv_omega | omega | scalar_tac)"
        zeros = "have h0 : (0#u64).val = 0 := rfl; have h1 : (0#usize).val = 0 := rfl; "
        reads = "(try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead, State.put_word_off] at *); "
        counted = ("(tidy; " + reads + "".join(f"have := {x}; " for x in haves) + zeros + "simp only [wide] at *; (try split_ifs at *) <;> "
                   "(try simp only [pick_none, pick_all, BitVec.lt_def] at *) <;> bv_omega)")
        absurd = ("(exfalso; " + reads + "".join(f"have := {x}; " for x in haves) + zeros +
                  "simp only [wide, flag_zero, flag_one, Classical.not_not, BitVec.lt_def] at *; bv_omega)")
        out = []

        def says(f, u):
            if f[0] == "field":
                return re.sub(r"\bs\.", f"{u}.", f[3])
            return f"{u}.get {f[1]}#5 = {f[2]}" if f[0] == "get" else f"{u}.word ({f[1]}) = {f[2]}"

        def carry(pad, n, known):
            """The facts behind stretch `n`."""
            now = []
            for i, (f, was) in enumerate(known):
                if f[0] == "get" and f[1] in st[n].wrote or f[0] == "field" and f[2] <= n:
                    continue
                if f[0] == "field":
                    regs_ = sorted({int(g) for g in re.findall(r"\bs\.get (\d+)#5", f[3])})
                    out.append(f"{pad}have hk{n}_{i} : {says(f, f'u{n}')} := by")
                    out.append(f"{pad}  rw [{', '.join(f'hw{n}.get (q := {g}#5) (by decide)' for g in regs_)}]; exact {was}")
                else:
                    through = f"(hw{n}.word _)" if f[0] == "word" else f"(hw{n}.get (by decide))"
                    out.append(f"{pad}have hk{n}_{i} : {says(f, f'u{n}')} := {through}.trans {was}")
                now.append((f, f"hk{n}_{i}"))
            return now

        def peel(pad, node):
            for _, kind, v, what, _ in chain.pures(node):
                if kind == "spec":
                    s_ = short(what[0])
                    if not any(f"theorem {s_}_spec" in f.read_text() for f in enter.PROOFS.glob("*.lean")):
                        raise ValueError(f"`{what[0]}` has no stretch and no specification")
                    out.append(f"{pad}refine Gen.Returns.bind (returns_of_spec (DeRTOS.Proofs.{s_}_spec {' '.join(what[1])})) fun {v} h{v} => ?_")
                else:
                    out.append(f"{pad}refine Gen.Returns.bind ({'sub' if what[1] == '-' else 'add'}_returns _ _) fun {v} h{v} => ?_")
            return chain.skip(node)

        def value_closers(k):
            hv = "".join(f" | (tidy; exact hv{j})" for j in range(k + 1)) + "".join(f" | (tidy; rw [ht{j}]; exact hv{j})" for j in range(k + 1))
            # Two numbers compared by the code (`seqz` of their difference)
            # and by the model.
            compared = (f"(tidy; (try simp only [lt_one, BitVec.xor_eq_zero_iff, UScalar.eq_equiv, decide_eq_true_eq] at *); "
                        f"{''.join(f'have := {x}; ' for x in haves)}split_ifs <;> first | decide | (exfalso; bv_omega))")
            return f"first | (tidy; done){hv} | (tidy; rfl) | {compared} | (simp; done) | (tidy; scalar_tac) | {counted} | {number()}"

        def leaf(pad, node, k, known, env):
            value = chain.named(node[1], env) if env else node[1]
            hc = f"hc{k}" if k is not None else "hc"
            out.append(f"{pad}refine Gen.Returns.ok_iff.mpr ?_")
            out.append(f"{pad}walk_" + (f"all {', '.join(f'{a:#x}#32' for a in self.ends.values())}" if self.inline else "out"))
            out.append(f"{pad}all_goals (")
            out.append(f"{pad}  subst_vars")
            out.append(f"{pad}  first")
            if bare:
                out.append(f"{pad}  | (refine Leads.here (show Back s {value} _ from ⟨?_, WroteIn.as_wrote (a := {frame}) (by wrote_since {hc})⟩)")
            elif self.inline:
                out.append(f"{pad}  | (refine Leads.here (show Back s {value} _ from ⟨?_, by wrote_since{'_all' if split else ''} {hc}⟩)")
            else:
                out.append(f"{pad}  | (refine Leads.here (show Back s {value} _ from ⟨by tidy, by wrote_all {hc}, ?_⟩)")
            if self.in_regs:
                out.append(f"{pad}     {value_closers(k if k is not None else -1)})")
                out.append(f"{pad}  | {absurd})")
                return
            out.append(f"{pad}     simp only [{', '.join(f'Told{i}' for i in range(len(self.told)))}]")
            out.append(f"{pad}     tidy")
            out.append(f"{pad}     all_goals (try simp (disch := first | decide_closed | bv_omega | fail) only [put_word_base, put_word_ahead,")
            out.append(f"{pad}       State.put_word_off, h.frame_out.word_right, State.put_word_same, and_self, and_true, true_and])")
            out.append(f"{pad}     all_goals (repeat' refine And.intro ?_ ?_)")
            out.append(f"{pad}     all_goals {value_closers(k if k is not None else -1)})")
            out.append(f"{pad}  | {absurd})")

        def field_closer(deep, n, f, k, known):
            mine = alias[(n, f)]
            hc = f"hc{k}" if k is not None else "hc"
            if mine == "guard":
                return f"{deep}· (have := hz{n}; omega)"
            have = next((h for g, h in known if g[0] == "field" and g[1:3] == (f, n)), None)
            if have:
                return f"{deep}· first | (tidy; done) | (tidy; exact {have}) | (tidy; simpa using {have})"
            # Without the line itself, whether it follows from the others.
            others = [x for x in haves if x != f"h.{mine}"]
            known_ = "".join(f"have := {x}; " for x in others)
            alone = ("(tidy; done) | " + "".join(f"(tidy; exact hv{j}) | " for j in range((k if k is not None else -1) + 1))
                     + f"({known_}first | bv_omega | omega | scalar_tac)"
                     + f" | (tidy; {known_}first | assumption | bv_omega | omega)"
                     + " | (tidy; simp only [Slice.len_val] at *; done)"
                     + f" | (tidy; simp only [Slice.len_val] at *; {known_}first | assumption | bv_omega | omega)"
                     + " | (refine ⟨?_, ?_⟩ <;> first | (tidy; done) | (tidy; rfl) | (tidy; simp [wide]; done))"
                     + f" | (show ∃ _, _; refine ⟨_, rfl, ?_⟩; {counted})")
            if mine is None:
                return f"{deep}· first | {alone}"
            if ("loaded", mine) in alias and alias[("loaded", mine)] is None:
                return f"{deep}· exact Loaded.wrote_nothing (a := {frame}) h.{mine} (by wrote_since {hc})"
            if ("loaded", mine) in alias:
                return f"{deep}· exact Loaded.wrote_in h.{mine} {since(hc)} h.{alias[('loaded', mine)]}"
            if ("apart", mine) in alias and alias[("apart", mine)][0] == "bare":
                args_ = "hj" if alias[("apart", mine)][1] == "one" else "j hj"
                return (f"{deep}· intro {args_}\n"
                        f"{deep}  exact (h.{mine} {args_}).kept (WroteIn.kept_all (rs := {mlist}) (a := {frame}) (by wrote_since {hc}) _ _) (by tidy) rfl")
            if ("apart", mine) in alias:
                form, names = alias[("apart", mine)]
                kept = lambda e, a: (f"{e}.kept (Kept.of_eq (WroteIn.kept (rs := {mlist}) {since(hc)}"
                                     f" {a}) (by bv_omega)) (by tidy) rfl")
                if form == "row":
                    return f"{deep}· intro j hj\n{deep}  exact {kept(f'(h.{mine} j hj)', f'(Apart.row h.{names[0]} (by omega))')}"
                if form == "one":
                    return f"{deep}· intro hj\n{deep}  exact {kept(f'(h.{mine} hj)', f'h.{names[0]}')}"
                # The first entry, then the others: each where its place says.
                return (f"{deep}· intro j hj\n{deep}  have e := h.{mine} j hj\n"
                        f"{deep}  by_cases hj0 : j = 0 <;> simp only [hj0, ↓reduceIte] at e ⊢"
                        + "".join(f"\n{deep}  · exact {kept('e', f'h.{a}')}" for a in names))
            return f"""{deep}· first
{deep}  | ((try clear h{mine}); (first | {alone}); trace "FREE {mine}")
{deep}  | ((first
{deep}      | (tidy; done)
{deep}      | (tidy; exact h.{mine})
{deep}      | (tidy; simp only [Slice.len_val]; exact h.{mine})
{deep}      | (tidy; simp only [Slice.len_val]; done)
{deep}      | exact Steps.of_eq h.{mine} (by tidy) (by tidy) rfl); trace "BOUND {mine}")"""

        def follow(pad, node, cur, k, known, env):
            """From `cur` (behind stretch `k`, or the entry) to what the
            model does next."""
            node = peel(pad, node)
            if node[0] == "if":
                if node[1] in env:
                    out.append(f"{pad}simp only [Bool.false_eq_true, ↓reduceIte]")
                    follow(pad, node[2] if env[node[1]] == "true" else node[3], cur, k, known, env)
                    return
                out.append(f"{pad}cases {node[1]}")
                out.append(f"{pad}· try simp only [Bool.false_eq_true, ↓reduceIte] at hv{k} ⊢")
                follow(pad + "  ", node[3], cur, k, known, env)
                out.append(f"{pad}· try simp only [↓reduceIte] at hv{k} ⊢")
                follow(pad + "  ", node[2], cur, k, known, env)
            elif node[0] == "match":
                # A value that is there or not: the result of a call, which
                # the call's theorem says in registers.
                var, arms = node[1], node[2]
                if sorted(a.split()[0] for a, _ in arms) != ["none", "some"]:
                    raise ValueError(f"a `match` on `{var}` that is not on whether it is there")
                if var in env:
                    head, *inner = chain.split(chain.bare(env[var]))
                    pattern, sub = next(a for a in arms if a[0].split()[0] == head)
                    more = dict(env)
                    more.update({v: e for v, e in zip(pattern.split()[1:], inner) if v != "_"})
                    out.append(f"{pad}try dsimp only")
                    follow(pad, sub, cur, k, known, more)
                    return
                x = next(a.split()[1] for a, _ in arms if a.startswith("some"))
                # A name of the stretch's own file, not the library's.
                defs = ", ".join(sorted({d if "." in d else f"{st[k].name}.{d}"
                                         for d in re.findall(r"[\w.]*\b(?:Kept|Given)\b", " ".join(st[k].said))})) if k is not None else ""
                out.append(f"{pad}rcases {var} with _ | {x}")
                for head in ("none", "some"):
                    sub = next(b for a, b in arms if a.split()[0] == head)
                    out.append(f"{pad}· try simp only [{defs}] at hv{k}" if defs else f"{pad}· skip")
                    if defs and head == "some":
                        # The value, and that it fits in its word.
                        out.append(f"{pad}  try obtain ⟨hv{k}, ht{k}, hn{k}⟩ := hv{k}")
                    out.append(f"{pad}  try dsimp only")
                    follow(pad + "  ", sub, cur, k, known, env)
            elif node[0] == "leaf":
                leaf(pad, node, k, known, env)
            else:
                n = self.calls.index(node)
                s = st[n]
                given = [chain.named(a, env) if env else a for a in args[n]]
                fixed = self.constants.get(s.guard, {}).get(4) if s.guard else None
                if fixed:
                    # A table whose length the caller fixes: never empty.
                    given_fixed = next(g for g, u in given_lines if u == f"{s.guard}.val.length = {fixed}")
                    out.append(f"{pad}have hz{n} : ¬{s.guard}.val.length = 0 := by have := h.{given_fixed}; omega")
                elif s.guard:
                    out.append(f"{pad}by_cases hz{n} : {s.guard}.val.length = 0")
                    fparams = list(header(s.function)[0])
                    values = [chain.named(v, dict(zip(fparams, node[3]))) for v in self.empty(s)]
                    values = [chain.named(v, env) if env else v for v in values]
                    pattern = node[1]
                    out.append(f"{pad}· rw [{short(s.function)}_empty {' '.join(given)} hz{n}]")
                    value = values[0] if len(values) == 1 else f"({', '.join(values)})"
                    out.append(f"{pad}  refine Gen.Returns.bind (p := fun r => r = {value}) (Gen.Returns.ok_iff.mpr rfl) fun r hr => ?_")
                    out.append(f"{pad}  subst hr")
                    out.append(f"{pad}  try simp only []")
                    more = dict(env)
                    for v, e in zip(pattern, values if len(pattern) > 1 else [value]):
                        if v != "_":
                            more[v] = e
                    follow(pad + "  ", node[4], cur, k, known, more)
                    out.append(f"{pad}· skip")
                    pad += "  "
                hc = f"hc{k}" if k is not None else "hc"
                w = f"w{n}"
                # What the link keeps of the facts, and what it makes.
                writes = self.wrote(self.entry if k is None else st[k].exit, {s.start})
                facts = [f for f, _ in known if not (f[0] == "get" and f[1] in writes) and not (f[0] == "field" and f[2] <= n)]
                if k is None:
                    facts = start_facts + [("get", g, f"s.get {g}#5") for g in keep if g not in writes]
                    facts += [("word", w, f"s.word ({w})") for w in linked_words]
                    # What the code before it leaves in saved registers
                    # (which calls keep too) and the first stretch keeps,
                    # when that is made of registers only.
                    facts += [("get", g, x) for g, x in sorted(self.values(self.entry, s.start).items())
                              if g in SAVED and g in writes and g not in s.wrote and x != f"s.get {g}#5" and "word" not in x]
                for (m, f_), j in sorted(carry_from.items()):
                    if j <= n < m and not any(g[0] == "field" and g[1:3] == (f_, m) for g in facts):
                        names_m = {b: e for b, e in zip(st[m].given, self.calls[m][3]) if b in st[m].names}
                        text_ = chain.named(dict(st[m].fields)[f_], names_m)
                        facts.append(("field", f_, m, chain.named(text_, env) if env else text_))
                there = " ∧ ".join([f"{s.name}.Before {' '.join(given)} {w}", wrote(w)]
                                   + [says(f, w) for f in facts])
                out.append(f"{pad}have link{n} : Leads {cur} fun {w} =>\n{pad}    ({there}) := by")
                out.append(f"{pad}  walk_all {s.start:#x}#32")
                out.append(f"{pad}  all_goals (")
                out.append(f"{pad}    subst_vars")
                out.append(f"{pad}    first")
                fields = ", ".join(["by is_loaded", "by tidy"] + ["?_"] * len(s.fields))
                out.append(f"{pad}    | (refine Leads.here ⟨⟨{fields}⟩, by wrote_since{'_all' if split else ''} {hc}{', ?_' * len(facts)}⟩")
                deep = pad + "       "
                for f, _ in s.fields:
                    out.append(field_closer(deep, n, f, k, known))
                for f in facts:
                    was = next((h for g, h in known if g == f), None)
                    if f[0] == "field" and not was:
                        out.append(field_closer(deep, f[2], f[1], k, []))
                    elif f[0] == "field":
                        out.append(f"{deep}· first | (tidy; done) | (tidy; exact {was}) | (tidy; simpa using {was})")
                    else:
                        out.append(f"{deep}· tidy")
                out[-1] += ")"
                out.append(f"{pad}    | {absurd})")
                out.append(f"{pad}refine returns_after link{n} fun {w} hl{n} => ?_")
                now = [(f, f"hf{n}_{i}") for i, f in enumerate(facts)]
                out.append(f"{pad}obtain ⟨hb{n}, hcw{n}{''.join(', ' + h for _, h in now)}⟩ := hl{n}")
                pattern = node[1]
                one = pattern[0] if len(pattern) == 1 else f"r{n}"
                lefts = used_left.get(n, {})
                out.append(f"{pad}refine returns_then ({s.name}.{'leaves' if lefts else 'called'} {' '.join(given)} {w} hb{n}) fun {one} u{n} hq{n} => ?_")
                if len(pattern) > 1:
                    out.append(f"{pad}obtain ⟨{', '.join(v if v != '_' else f'_x{n}' for v in pattern)}⟩ := r{n}")
                if lefts:
                    regs_left = list(self.left(s))
                    out.append(f"{pad}obtain ⟨⟨hpc{n}, hw{n}, hv{n}⟩, {', '.join(f'hl{n}_{i}' for i in range(len(regs_left)))}⟩ := hq{n}")
                    hfs = ", ".join(h for _, h in now) or "and_self"
                    for reg, expr in sorted(lefts.items()):
                        out.append(f"{pad}have hL{n}_{reg} : u{n}.get {reg}#5 = {expr} := by")
                        out.append(f"{pad}  rw [hl{n}_{regs_left.index(reg)}]; first | rfl | (simp only [{hfs}]; done) | (tidy; done)")
                else:
                    out.append(f"{pad}obtain ⟨hpc{n}, hw{n}, hv{n}⟩ := hq{n}")
                out.append(f"{pad}try obtain ⟨hv{n}, ht{n}⟩ := hv{n}")
                if split:
                    out.append(f"{pad}have hc{n} : {wrote(f'u{n}')} := "
                               f"WroteAll.then (zs := {mlist}) hcw{n} (hw{n}.all _) (by decide) (by decide)")
                else:
                    out.append(f"{pad}have hc{n} : WroteIn {mlist} ({frame}) {self.frame} s u{n} := "
                               f"WroteIn.then (zs := {mlist}) hcw{n} (hw{n}.inside _ _) (by decide) (by decide)")
                out.append(f"{pad}have hload{n} : Loaded u{n}.mem entry code := hw{n}.1 ▸ hb{n}.loaded")
                follow(pad, node[4], f"u{n}", n, carry(pad, n, now) + [(("get", reg, expr), f"hL{n}_{reg}") for reg, expr in sorted(lefts.items())], env)

        if wrong:
            given_lines = [(n, re.sub(r"= 0#32$", "= 1#32", t) if t.endswith("= 0#32") else re.sub(r"= 1#32$", "= 0#32", t))
                           for n, t in given_lines]
        if split:
            out.append(f"  have hc : {wrote('s')} := WroteAll.none _ _ _")
            out.append(f"  have hin : ∀ p ∈ {stored}, (p.1 - ({frame})).toNat + p.2 ≤ {self.frame} := by")
            out.append("    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]")
            out.append("    repeat' apply And.intro")
            out.append("    all_goals bv_omega")
        else:
            out.append(f"  have hc : WroteIn {mlist} ({frame}) {self.frame} s s := WroteIn.none _ _ _ _")
        out.append("  have hload := h.loaded\n  have hpc := h.pc" + ("" if bare else "\n  have hcf := h.code_frame")
                   + ("" if self.in_regs else "\n  have hco := h.code_out\n  have hfo := h.frame_out"))
        for n, _ in given_lines + [(n, t) for n, t in lines if not re.search(r"∀|Steps|Loaded", t)]:
            out.append(f"  have h{n} := h.{n}")
        follow("  ", self.tree, "s", None, [], {})
        # The value that the model's function returns for an empty table.
        empties = ""
        for s in st:
            if s.guard and not self.constants.get(s.guard, {}).get(4):
                fparams = list(header(s.function)[0])
                values = [chain.named(v, dict(zip(fparams, s.given))) for v in self.empty(s)]
                value = values[0] if len(values) == 1 else f"({', '.join(values)})"
                empties += f"""/-- With an empty table the model's function returns what it gives its
loop to begin with. -/
theorem {short(s.function)}_empty {s.binders} (hz : {s.guard}.val.length = 0) :
    {s.function} {' '.join(s.given)} = ok {value} := by
  unfold {s.function} {s.function}_loop
  rw [loop.eq_1]
  simp [{s.function}_loop.body, hz]

"""
        params = " ".join(f"({n} : {t})" for n, t in self.params if n not in self.picked)
        mine = " ".join(n for n, _ in self.params if n not in self.picked)
        proven, post = enter.specification(self.function, self.given)
        told = ""
        for i, (kind, arms) in enumerate(self.told):
            told += f"def Told{i} (w : Word → Word) (p : Word) : {kind} → Prop\n"
            for pattern, _, said in arms:
                told += f"  | {pattern} => {' ∧ '.join(said) if said else 'True'}\n"
            told += "\n"
        result = self.in_regs or " ∧ ".join(f"Told{i} s.word (s0.get 10#5) {enter.parts('r', len(self.told))[i]}" for i in range(len(self.told)))
        areas = f"[({frame0}, {self.frame})]" if self.in_regs else f"[({frame0}, {self.frame}), (s0.get 10#5, {self.size})]"
        out_lines = "" if self.in_regs else f"""
  code_out : Apart entry code.size (s.get 10#5) {self.size}
  frame_out : Apart ({frame}) {self.frame} (s.get 10#5) {self.size}"""
        loaded_back = "(tidy; done)" if self.in_regs else "(simp (disch := first | bv_omega | fail) only [hfo.word_left]; tidy; done)"
        where = "in `a0`" if self.in_regs else "where `a0` said"
        imports = sorted({f"import MC.Find.{image}.Before.{s.name}" for s in st})
        # Functions of the model that only call one with a stretch.
        body = enter.MODEL.read_text()
        body = body[max(body.find(f"\ndef {self.function}\n"), body.find(f"\ndef {self.function} ")):].partition(":= do\n")[2].split("\n\n")[0]
        stretched = {s.function for s in st}
        wrappers = "".join(sorted({f" {g.group(1)}" for g in re.finditer(r"← (\S+) (.*)", body)
                                   if g.group(1) not in stretched and chain.unwrapped(g.group(1), chain.split(g.group(2)), stretched)}))
        lines_text = "".join(f"  {n} : {t}{nl}" for n, t in given_lines + lines + aparts)
        if self.inline:
            # The wrong statement: each value goes where the other goes.
            ends = {"true": self.ends["false"], "false": self.ends["true"]} if wrong else self.ends
            title = f"`{self.function}` in its caller, from its first stretch to where the caller goes on"
            about = f"""Written by `tools/whole.py`. The compiler put the function into its
caller. The model's function calls {len(st)} functions with a loop each:
{", ".join(f"`{s.function}`" for s in st)}. The machine's code for them is the stretches
`{'`, `'.join(s.name for s in st)}`; the code between them and behind them decides where
the caller goes on: to {ends['true']:#x} where the result is true, to
{ends['false']:#x} where it is false. Where a table may be empty both cases are
taken: the stretch, or the code that passes its loop by."""
            area = "" if bare else f"\n  code_frame : Apart entry code.size ({frame}) {self.frame}"
            before = f"""/-- At the first stretch: where the arguments are, and what the
stretches ask for that the code does not make{"" if bare else ", and where the words of the stack lie that the code stores to"}. -/
structure Before {params} (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = {self.entry:#x}#32
{lines_text.rstrip(nl)}{area}
"""
            back = f"""/-- Where the caller goes on, which the result decides, and of the
state `s0` at the first stretch the memory{"" if bare else f" outside the words of the stack that the code stores to" if split else f" outside {self.frame} bytes of the stack"} and every register that the
code does not write. -/
def Back (s0 : State) (r : {self.rtype}) (s : State) : Prop :=
  s.pc = (if r then {ends['true']:#x}#32 else {ends['false']:#x}#32) ∧ {f"Wrote {mlist} s0 s" if bare else f"WroteAll {mlist} {stored0} s0 s" if split else f"WroteIn {mlist} ({frame0}) {self.frame} s0 s"}
"""
        else:
            title = f"`{self.function}`, from its first instruction to its return"
            about = f"""Written by `tools/whole.py`. The model's function calls {len(st)} functions
with a loop each: {", ".join(f"`{s.function}`" for s in st)}. The machine's code for
them is the stretches `{'`, `'.join(s.name for s in st)}`; the code around them makes
a frame of {self.frame} bytes, saves {", ".join(REG[r] for r in sorted(self.saved))} in it and loads them back, and {"leaves" if self.in_regs else "stores"}
the result {"in `a0`" if self.in_regs else "where `a0` says"}. Where a table may be empty both cases are
taken: the stretch, or the code that passes its loop by."""
            before = f"""/-- At the first instruction: where the arguments are, what the
stretches ask for that the code does not make, and where the frame{" lies" if self.in_regs else " and the"}
{"" if self.in_regs else "result lie"}. -/
structure Before {params} (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = {self.entry:#x}#32
{lines_text}  code_frame : Apart entry code.size ({frame}) {self.frame}{out_lines}
"""
            back = f"""/-- Back at the caller: the result {where}, and of the state `s0`
at the first instruction the memory outside the frame{"" if self.in_regs else " and the result"}, and
every register that the function does not write or loads back. -/
def Back (s0 : State) (r : {self.rtype}) (s : State) : Prop :=
  s.pc = s0.get 1#5 &&& 4294967294#32 ∧
  WroteAll {blist} {areas} s0 s ∧
  {result}
"""
        since_all = ""
        if split:
            def member(k):
                m = "List.mem_cons_self .."
                for _ in range(k):
                    m = f"List.mem_cons_of_mem _ ({m})"
                return m
            puts = "".join(f"\n    | (refine WroteAll.put ?_ _ _ ({member(k)}) ?hb; case hb => bv_omega)"
                           for k in range(len(self.stored)))
            since_all = f"""set_option hygiene false in
/-- As `wrote_since`, of the words of the stack that the code stores to. -/
local macro "wrote_since_all " base:term : tactic => `(tactic| (
  repeat (with_reducible first
    | refine WroteAll.jump ?_ _
    | (refine WroteAll.set ?_ ?hr _; case hr => decide){puts})
  first | exact $base | exact Wrote.all $base _))

"""
        return f"""{nl.join(imports)}
import MC.Find.Frame
import DeRTOS.Proofs.Kernel

/-!
# {title}

{about}
-/

open MC MC.Image.{image}
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.{image}.{"Inline" if self.inline else "Whole"}{self.name}

{told}{before}
{back}
{empties}set_option hygiene false in
/-- What the machine wrote since the first state, before the frame is left. -/
local macro "wrote_since " base:term : tactic => `(tactic| (
  (repeat (with_reducible first | refine WroteIn.jump ?_ _ | refine WroteIn.set ?_ (by decide) _ | refine WroteIn.put ?_ _ _ ?_ | refine Wrote.jump ?_ _ | refine Wrote.set ?_ (by decide) _))
  all_goals first | exact $base | exact Wrote.inside $base _ _ | (simp; done) | bv_omega))

{since_all}set_option hygiene false in
/-- What the machine wrote since the first state, at the return: stores
into the frame and the result, and registers loaded back. -/
local macro "wrote_all " base:term : tactic => `(tactic| (
  repeat (with_reducible first
    | refine WroteAll.jump ?_ _
    | (refine WroteAll.set ?_ ?hr _; case hr => decide)
    | (refine WroteAll.back ?_ (by decide) _ ?hv; case hv => {loaded_back})
    | (refine WroteAll.put ?_ _ _ (List.mem_cons_self ..) ?hb; case hb => bv_omega)
    | (refine WroteAll.put ?_ _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ?hb; case hb => bv_omega))
  exact (($base).all (List.mem_cons_self ..)).wider (by decide)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 25600000 in
/-- Where the model's function returns a value, the machine gets from the
first instruction back to the caller with that value. -/
theorem returns {params} (s : State) (h : Before {mine} s) :
    Gen.Returns ({self.function} {' '.join(self.given)}) fun r => Leads s (Back s r) := by
  unfold {self.function}{wrappers}
  simp only []
{nl.join(out)}

section
open DeRTOS.Spec DeRTOS.Proofs

/-- With what is proven of the source (`{proven.split(".")[-1]}`). -/
theorem computes {params} (s : State) (h : Before {mine} s) :
    {self.function} {' '.join(self.given)} ⦃ r =>
      ({post}) ∧ Leads s (Back s r) ⦄ :=
  meets ({proven} {' '.join(self.given)}) (returns {mine} s h)

end

#print axioms computes

end MC.Find.{image}.{"Inline" if self.inline else "Whole"}{self.name}
"""

    def left(self, s):
        """The registers that the code before a stretch's loop sets and the
        loop keeps, with what they hold, said of the stretch's start `s0`."""
        file = (HERE / f"lean/MC/Find/{self.image}/Before/{s.name}.lean").read_text()
        m = re.search(r"^def Left \(s0 s : State\) : Prop := (.*)$", file, re.M)
        if not m or "theorem leaves " not in file:
            return {}
        out = {}
        for c in chain.split(m.group(1), " ∧ "):
            g = re.fullmatch(r"s\.get (\d+)#5 = (.*)", chain.bare(c))
            if g:
                out[int(g.group(1))] = g.group(2)
        return out

    def kept_of(self, stretch, kind):
        """The shift and the stride of an entry or a row of a stretch's
        loop (in an image, and its name), from the loop's file."""
        file = (HERE / f"lean/MC/Find/{stretch[0]}/{stretch[1]}.lean").read_text()
        m = re.search(rf"^theorem {kind}\.kept .*?\(hk : MC\.Find\.Kept s u (?:\(p - (\d+)#32\)|p) (\d+)\)", file, re.M | re.S)
        if not m:
            raise ValueError(f"`{stretch}.{kind}` has no `kept`")
        return int(m.group(1) or 0), int(m.group(2))

    def empty(self, s):
        """What the model's function of a stretch returns for an empty
        table, in the names of its arguments."""
        whole = enter.MODEL.read_text()
        body = re.search(rf"^def {re.escape(s.function)}_loop\.body\n((?:  .*\n)+)", whole, re.M).group(1)
        params = enter.binders(body.split(":=")[0])
        done = re.search(r"ok \(done (.*)\)\s*$", body.strip(), re.S).group(1).strip()
        at = max(whole.find(f"\ndef {s.function}\n"), whole.find(f"\ndef {s.function} "))
        call = whole[at:].partition(":= do\n")[2].split("\n")[0].split()
        if call[0] != f"{s.function}_loop":
            raise ValueError(f"what `{s.function}` returns for an empty table is not read")
        names = dict(zip(params, call[1:]))
        return [chain.named(chain.bare(p), names) for p in chain.split(chain.bare(done), ", ")]

    def every_pure(self, node):
        if node[0] == "pure":
            return [node] + self.every_pure(node[4])
        if node[0] == "call":
            return self.every_pure(node[4])
        if node[0] == "if":
            return self.every_pure(node[2]) + self.every_pure(node[3])
        if node[0] == "match":
            return [n for _, sub in node[2] for n in self.every_pure(sub)]
        return []

    def widen(self):
        """The arguments, but those of an arm, that the model's steps
        without a stretch use."""
        used = " ".join(" ".join(n[3][1]) if n[1] == "spec" else f"{n[3][0]} {n[3][2]}" for n in self.every_pure(self.tree))
        inner = {v.split()[1] for v in self.picked.values() if " " in v}
        return [(n, t) for n, t in self.params if n not in self.picked and n not in inner
                and re.search(rf"(?<![\w.«]){re.escape(n)}(?![\w»])", used) and t.replace("Std.", "") in ("U64", "Usize")]

    def wide_ways(self):
        return list(itertools.product(*(self.candidates(n, t) for n, t in self.widen())))


def main():
    image, program, function = sys.argv[1:4]
    picked = dict(a.split("=", 1) for a in sys.argv[4:])
    try:
        whole = Whole(image, program, function, picked)
        ways = [(c, w) for c in whole.choices for w in whole.wide_ways()]
        whole.text(*ways[0])
    except ValueError as why:
        print(f"| `{function}` | | {why} |")
        sys.exit(1)
    module = f"MC/Find/{image}/{'Inline' if whole.inline else 'Whole'}/{whole.name}"
    enter.checked("MC/Find/Frame")
    for s in {s.name for c in whole.choices for s in c}:
        enter.checked(f"MC/Find/{image}/Before/{s}")

    def said(lean):
        t = trial.Trial(module, lean)
        try:
            run = subprocess.run([HERE / "check.sh", module], capture_output=True, text=True, timeout=3600,
                                 env={**os.environ, "MC_OVER": t.over.name})
        except subprocess.TimeoutExpired:
            return None
        out = run.stdout + run.stderr
        if os.environ.get("WHOLE_LOG"):
            pathlib.Path(os.environ["WHOLE_LOG"]).write_text(lean + "\n-----\n" + out)
        return out if run.returncode == 0 and "error" not in out and "sorry" not in out else False

    def verdict(way):
        try:
            lean = whole.text(*way)
        except ValueError:
            return False, None, None
        out = said(lean)
        if not out:
            return out, None, None
        # A line follows from the others only if it did so everywhere.
        free = set(re.findall(r"^FREE (\w+)$", out, re.M)) - set(re.findall(r"^BOUND (\w+)$", out, re.M))
        lean = whole.text(*way, free)
        if not said(lean):
            return False, None, None
        try:
            control = said(whole.text(*way, free, wrong=True))
        except ValueError:
            control = "none"
        return True, lean, control

    failed, proven, rows = False, 0, []
    for way, (yes, lean, control) in zip(ways, trial.each(ways, verdict)):
        rows.append(f"| `{function}` | {' → '.join(s.name for s in way[0])} | {'; '.join(', '.join(p) for p in way[1]) or '-'} | "
                    f"{'proven' if yes else 'refused' if yes is False else 'not ended'} | "
                    f"{'' if not yes else 'none' if control == 'none' else 'refused' if control is False else 'not ended' if control is None else 'ACCEPTED'} |")
        print(rows[-1], flush=True)
        if yes:
            proven += 1
            file = HERE / f"lean/{module}.lean"
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_text(lean)
            failed |= control not in (False, "none")
    print("\n| Function | Stretches | Arguments of two words in | Said by Lean | The wrong statement |\n|---|---|---|---|---|")
    print("\n".join(rows))
    sys.exit(failed or proven != 1)


if __name__ == "__main__":
    main()
