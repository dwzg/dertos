"""One stretch of code after another, against a function of the model.

`tools/enter.py` proves one stretch: from the code before a loop to behind
it, against the function of the model that is this loop. A function of the
model that calls several of them is a chain of binds, with `if`s between.
This tool reads that chain from the model, finds the stretches in the
image, follows the code between them (branches, stores of constants to
the stack), and writes one theorem about the calling function: from the
first stretch to where the ways meet again.

    chain.py <Image> <program> <function> [<argument>=<value> ...]

`<argument>=<value>` picks the arm of a `match` on an argument. What is
assumed is the first stretch's condition and those lines of the later
ones that the code and the earlier results do not make true. Where a
result is behind the chain is searched: Lean is the judge.
"""
import itertools
import os
import pathlib
import re
import subprocess
import sys

import enter
import outline
import trial

HERE = enter.HERE
REG = enter.REG
LIMIT = 16      # instructions between two stretches


def split(text, mark=" "):
    """The parts of `text` between `mark`s that are in no bracket."""
    out, depth, last, k = [], 0, 0, 0
    while k < len(text):
        depth += (text[k] in "([") - (text[k] in ")]")
        if depth == 0 and text.startswith(mark, k):
            out.append(text[last:k])
            last = k + len(mark)
            k = last
            continue
        k += 1
    return [p for p in out + [text[last:]] if p]


def bare(text):
    """Without brackets around the whole."""
    text = text.strip()
    while text.startswith("(") and text.endswith(")"):
        depth = 0
        for k, c in enumerate(text):
            depth += (c == "(") - (c == ")")
            if depth == 0 and k < len(text) - 1:
                return text
        text = text[1:-1].strip()
    return text


def named(text, names):
    """`text` with every name of `names` replaced by what it stands for."""
    if not names:
        return text
    return re.sub(r"(?<![\w.«#])(" + "|".join(re.escape(n) for n in names) + r")(?![\w»])",
                  lambda g: names[g.group(1)], text)


class Stretch:
    """What `enter.py` proved of one loop."""

    def __init__(self, image, name):
        self.name = name
        file = (HERE / f"lean/MC/Find/{image}/Before/{name}.lean").read_text()
        m = re.search(r"^theorem called (.*) \(s : State\) \(h : Before (.*) s\) :\n    Gen\.Returns \((\S+) (.*)\) fun r =>", file, re.M)
        self.binders, self.function, self.given = m.group(1), m.group(3), split(m.group(4))
        self.names = enter.binders(self.binders)
        m = re.search(r"^structure Before .*where\n((?:  .*\n)+)", file, re.M)
        self.fields = [(f.group(1), " ".join(f.group(2).split())) for f in re.finditer(r"^  (\w+) : ((?:.*)(?:\n    .*)*)", m.group(1), re.M)]
        self.start = int(dict(self.fields)["pc"].split("= ")[1].split("#")[0], 16)
        self.fields = [(f, t) for f, t in self.fields if f not in ("loaded", "pc")]
        m = re.search(r"^def Behind \(s0 : State\) \(r : (.*)\) \(s : State\) : Prop := s\.pc = (0x[0-9a-f]+)#32 ∧ (Wrote(?:In)?) \[([^\]]*)\] (.*?)s0 s ∧ (.*)$", file, re.M)
        if not m or m.group(3) != "Wrote" or m.group(5):
            raise ValueError(f"`{name}` is not read")
        self.rtype, self.exit = split(m.group(1), " × "), int(m.group(2), 16)
        self.wrote = {int(x.split("#")[0]) for x in m.group(4).split(", ") if x}
        self.said = [bare(c) for c in split(bare(m.group(6)), " ∧ ")]
        self.said = [d for c in self.said for d in ([bare(x) for x in split(c, " ∧ ")])]
        self.guard = next((g.group(1) for _, t in self.fields for g in [re.fullmatch(r"0 < (\w+)\.val\.length", t)] if g), None)

    def place(self, part):
        """The registers in which the part `part` of the result is behind
        the stretch as a number, the one of the loop's theorem first."""
        mine = [c for c in self.said if re.search(rf"(?<![\w.]){re.escape(part)}\.val", c)]
        m = re.fullmatch(r"\(s\.get (\d+)#5\)\.toNat = " + re.escape(part) + r"\.val", mine[0]) if len(mine) == 1 else None
        if not m:
            raise ValueError(f"a result of `{self.name}` is not a number in one register")
        found = [int(m.group(1))]
        for c in self.said:
            t = re.fullmatch(r"s\.get (\d+)#5 = s\.get (\d+)#5", c)
            if t and int(t.group(2)) == found[0]:
                found.append(int(t.group(1)))
        return found

    def empty(self):
        """What the model's function returns for an empty table: the
        values that it gives its loop to begin with."""
        whole = enter.MODEL.read_text()
        at = max(whole.find(f"\ndef {self.function}\n"), whole.find(f"\ndef {self.function} "))
        given = whole[at:].partition(":= do\n")[2].split("\n")[0].split()
        values = [g for g in given[1:-1] if "#" in g]
        if given[:1] != [self.function + "_loop"] or len(values) != len(self.rtype) or self.guard is None:
            raise ValueError(f"what `{self.function}` returns for an empty table is not read")
        return values


def model(function, picked):
    """The function of the model: its arguments with their types, the type
    of its result, and its body as a tree of calls, `if`s and results."""
    whole = enter.MODEL.read_text()
    at = max(whole.find(f"\ndef {function}\n"), whole.find(f"\ndef {function} "))
    if at < 0:
        raise ValueError("the function is not in the model")
    header, _, rest = whole[at:].partition(":= do\n")
    params = [(n, " ".join(t.split())) for group, t in re.findall(r"\(([^():]+) : ((?:[^()]|\([^()]*\))+)\)", header) for n in group.split()]
    rtype = re.search(r"Result (.*?)\s*$", header.strip(), re.S).group(1)
    lines = rest.split("\n\n")[0].split("\n")
    while lines and (m := re.fullmatch(r"(\s*)match (\S+) with", lines[0])):
        if m.group(2) not in picked:
            raise ValueError(f"which arm of the `match` on `{m.group(2)}` is not said")
        arm, inside, pad = [], False, len(m.group(1))
        for line in lines[1:]:
            if re.match(rf"\s{{{pad}}}\| ", line):
                inside = line.strip() == f"| {picked[m.group(2)]} =>"
            elif inside:
                arm.append(line)
        if not arm:
            raise ValueError("the arm is not found")
        lines = arm
    pure = {}

    def tree(lines):
        line, rest = lines[0].strip(), lines[1:]
        if m := re.fullmatch(r"let (\w+) := (.*)", line):
            pure[m.group(1)] = f"({named(m.group(2), pure)})"
            return tree(rest)
        if m := re.fullmatch(r"let (.*?) ← (\S+) (.*)", line):
            return ("call", [x.strip() for x in m.group(1).strip("()").split(",")], m.group(2),
                    [named(a, pure) for a in split(m.group(3))], tree(rest))
        if (m := re.fullmatch(r"if (\w+)(?: then)?", line)) and (line.endswith("then") or rest[0].strip() == "then"):
            pad = len(lines[0]) - len(lines[0].lstrip())
            rest = rest if line.endswith("then") else rest[1:]
            k = next(k for k, l in enumerate(rest) if len(l) - len(l.lstrip()) == pad and l.strip().startswith("else"))
            other = rest[k].strip()[4:].strip()
            return ("if", m.group(1), tree(rest[:k]), tree(([" " * pad + other] if other else []) + rest[k + 1:]))
        if m := re.fullmatch(r"ok (.*)", line):
            return ("leaf", named(m.group(1), pure))
        raise ValueError(f"a line of the model that is not read: `{line}`")

    return params, rtype.replace("Std.", ""), tree(lines)


class Chain:
    """The stretches of a function of the model in an image, and the code
    between them."""

    def __init__(self, image, code, function, picked):
        self.image, self.function, self.picked = image, function, picked
        self.at = {a: (op, args) for a, op, args in code}
        self.after = {a: b for (a, _, _), (b, _, _) in zip(code, code[1:])}
        self.params, self.rtype, self.tree = model(function, picked)
        names = sorted(p.stem for p in (HERE / f"lean/MC/Find/{image}/Before").glob("*.lean") if p.stem != "Try")
        every = []
        for n in names:
            try:
                every.append(Stretch(image, n))
            except (ValueError, AttributeError):
                pass        # a stretch in a form that a chain does not use yet
        self.starts = {s.start for s in every}
        # The calls of the model, in order, and a stretch for each: the
        # one that the code behind the stretch before it leads to.
        self.calls, self.leaves, self.leaving = [], [], set()
        self.number(self.tree)
        self.stretches = []
        for k, (_, _, f, _, _) in enumerate(self.calls):
            fits = [s for s in every if s.function == f]
            if k:
                fits = [s for s in fits if self.ways(self.stretches[-1].exit, {s.start})]
            if not fits:
                raise ValueError(f"no stretch for `{f}`" + (" behind the one before it" if k else ""))
            self.stretches.append(fits[0])
        last = self.stretches[-1].exit
        line, a = [], last
        while len(line) < LIMIT and a in self.at and self.at[a][0] not in outline.BRANCH:
            a = outline.target(self.at[a][1]) if self.at[a][0] == "j" else self.after[a]
            line.append(a)
        sources = [self.stretches[k].exit for k in self.leaving]
        self.join = next((a for a in line if all(self.ways(x, {a}) for x in sources)), None)
        if self.join is None:
            raise ValueError("the ways do not meet behind the last stretch")
        self.links, self.known, self.kept, self.early, self.between = {}, {}, {}, set(), set()
        self.plan(self.tree, None, [])

    def number(self, node, k=None):
        """Numbers the calls and the results of the tree; `leaving` are
        the calls behind which a result is returned."""
        if node[0] == "call":
            self.calls.append(node)
            self.number(node[4], len(self.calls) - 1)
        elif node[0] == "if":
            self.number(node[2], k)
            self.number(node[3], k)
        else:
            self.leaves.append(node)
            self.leaving.add(k)

    def ways(self, start, ends):
        """The ways of at most `LIMIT` instructions from `start` to one of
        `ends`, through no other stretch."""
        found = []

        def go(a, way):
            if a in ends and way:
                found.append((a, way))
                return
            if len(way) >= LIMIT or a not in self.at or (way and a in self.starts):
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

    def stored(self, start, end):
        """What the one way from `start` to `end` does: the word of the
        stack that it stores to with what it stores (a constant, or a
        register), the registers it writes, and those that it leaves a
        constant in."""
        ways = self.ways(start, {end})
        if len(ways) != 1:
            raise ValueError(f"{len(ways)} ways from {start:#x} to {end:#x}")
        values, word, wrote = enter.Values(), None, set()
        for _, op, args in ways[0][1]:
            if op in outline.STORE:
                m = re.fullmatch(r"(\w+),\s*(-?\w+)\(sp\)", args.split("#")[0].strip())
                held = values.get(m.group(1)) if m else None
                if op not in ("sw", "swsp") or not m or (held[0] is not None and m.group(1) in values.held):
                    raise ValueError(f"a store between two stretches that is not followed, at {start:#x}")
                word = (int(m.group(2), 0), held[1] % 2**32 if held[0] is None else REG.index(m.group(1)), held[0] is None)
            elif op not in outline.BRANCH and op != "j":
                rd = outline.written(op, args)
                if not values.step(op, args):
                    if rd is None:
                        raise ValueError(f"an instruction between two stretches that is not followed: `{op} {args}`")
                    values.held[rd] = ("?", 0)      # some value, no constant
                if rd:
                    wrote.add(REG.index(rd))
        self.between |= wrote
        consts = {REG.index(x): v[1] % 2**32 for x, v in values.held.items() if v[0] is None}
        return word, wrote, consts

    def onward(self, facts, word, wrote, consts):
        """The constants that are known behind a way: those before it that
        it does not write over, and its own."""
        if word and not word[2]:
            raise ValueError("a result is stored before the last stretch")
        facts = [f for f in facts if not (f[0] == "reg" and f[1] in wrote) and not (f[0] == "word" and word)]
        return facts + ([("word", word[0], word[1])] if word else []) + [("reg", x, c) for x, c in sorted(consts.items())]

    def plan(self, node, k, facts):
        """For every stretch the constants that are known where it begins,
        and for every result what is known where the ways meet."""
        if node[0] == "if":
            self.plan(node[2], k, facts)
            self.plan(node[3], k, facts)
        elif node[0] == "leaf":
            word, wrote, consts = self.stored(self.stretches[k].exit, self.join)
            if word and not word[2]:
                self.kept[self.leaves.index(node)] = word[:2]
                facts = self.onward(facts, None, wrote, consts)
            else:
                facts = self.onward(facts, word, wrote, consts)
            self.known.setdefault(self.leaves.index(node), []).append(facts)
        else:
            n = self.calls.index(node)
            if k is not None:
                # The code may ask whether the table is empty and pass
                # the last loop by.
                if node[4][0] == "leaf" and self.ways(self.stretches[k].exit, {self.join}):
                    self.stretches[n].empty()
                    self.early.add(n)
                    self.known.setdefault(self.leaves.index(node[4]), []).append(
                        self.onward(facts, *self.stored(self.stretches[k].exit, self.join)))
                facts = self.onward(facts, *self.stored(self.stretches[k].exit, self.stretches[n].start))
                facts = [f for f in facts if not (f[0] == "reg" and f[1] in self.stretches[n].wrote)]
                self.links[n] = facts
            self.plan(node[4], n, facts)

    def places(self):
        """For every result, the variables in it that are results of
        stretches: the call, the part, and the registers to try; `None`
        is the word of the stack that the code stores the result to."""
        out = []
        for key, leaf in enumerate(self.leaves):
            mine = []
            for k, (_, pattern, _, _, _) in enumerate(self.calls):
                for c, v in enumerate(pattern):
                    if v != "_" and re.search(rf"(?<![\w.]){re.escape(v)}(?!\w)", leaf[1]) and self.reaches(self.calls[k], leaf):
                        part = enter.parts("r", len(pattern))[c] if len(pattern) > 1 else "r"
                        regs = self.stretches[k].place(part)
                        if key in self.kept:
                            if self.kept[key][1] not in regs:
                                raise ValueError("what is stored behind the last stretch is no result")
                            regs = regs + [None]
                        mine.append((v, k, c, regs))
            if key in self.kept and len(mine) != 1:
                raise ValueError("a store behind the last stretch, and not one result")
            out.append(mine)
        return out

    def reaches(self, node, leaf):
        return node is leaf or (node[0] == "call" and self.reaches(node[4], leaf)) or \
            (node[0] == "if" and (self.reaches(node[2], leaf) or self.reaches(node[3], leaf)))

    def text(self, way, free=(), wrong=False):
        """The Lean file. `way` gives a place for every variable of every
        result. A line in `free` is not assumed. With `wrong` constants
        are said of the wrong results."""
        image, st = self.image, self.stretches
        places = self.places()
        # What is said of a result: the constants that every way to it
        # leaves, in the places where every result has one.
        agreed = {key: [f for f in ways[0] if all(f in w or (f[0] == "word" and key in self.kept) for w in ways)]
                  for key, ways in self.known.items()}
        offs = {f[1] for fs in self.known.values() for w in fs for f in w if f[0] == "word"} | {w[0] for w in self.kept.values()}
        if len(offs) > 1:
            raise ValueError("stores to more than one word of the stack")
        off = offs.pop() if offs else None
        shared = [p for p in sorted({f[:2] for fs in agreed.values() for f in fs})
                  if p[0] == "word" or all(any(f[:2] == p for f in fs) for fs in agreed.values())]
        consts = {key: [f for f in fs if f[:2] in shared and not (f[0] == "word" and key in self.kept)] for key, fs in agreed.items()}
        if wrong:
            for p in shared:
                values = sorted({f[2] for fs in consts.values() for f in fs if f[:2] == p})
                if len(values) > 1:
                    turn = dict(zip(values, values[1:] + values[:1]))
                    consts = {key: [(f[0], f[1], turn[f[2]]) if f[:2] == p else f for f in fs] for key, fs in consts.items()}
                    break
            else:
                raise ValueError("no two constants to exchange")
        regs = sorted(set().union(*(s.wrote for s in st)) | self.between)
        rlist = "[" + ", ".join(f"{n}#5" for n in regs) + "]"
        area = lambda s0: f"({s0}.get 2#5 + {off}#32)"
        wrote = lambda s0, s, stores=True: f"WroteIn {rlist} {area(s0)} 4 {s0} {s}" if off is not None and stores else f"Wrote {rlist} {s0} {s}"
        term = lambda f, s0, s: f"{s}.word {area(s0)}" if f[0] == "word" else f"{s}.get {f[1]}#5"
        says = lambda f, s0, s: f"{term(f, s0, s)} = {f[2]}#32"

        def result(key, s0, s, r):
            """What holds behind the chain where result `key` is returned."""
            said = [f"{r} = {self.leaves[key][1]}"] + [says(f, s0, s) for f in consts[key]]
            for (v, _, _, _), reg in zip(places[key], way[key]):
                said.append(f"({s}.word {area(s0)}).toNat = {v}.val" if reg is None else f"({s}.get {reg}#5).toNat = {v}.val")
            names = [v for v, _, _, _ in places[key]]
            return ("(∃ " + " ".join(names) + ", " if names else "(") + " ∧ ".join(said) + ")"

        def behind(s0, s, r):
            cases = [result(k, s0, s, r) for k in range(len(self.leaves))]
            return f"{s}.pc = {self.join:#x}#32 ∧ {wrote(s0, s)} ∧ ({' ∨ '.join(cases)})"

        def into(key, parts_):
            """The proof term that picks result `key` among the cases."""
            term_ = f"⟨{parts_}⟩"
            if key < len(self.leaves) - 1:
                term_ = f"Or.inl {term_}"
            for _ in range(key):
                term_ = f"Or.inr ({term_})"
            return term_

        # What is assumed: the first stretch's condition, and of the
        # later ones the lines that name nothing the model computes.
        bound = {v for _, pattern, _, _, _ in self.calls for v in pattern}
        args, lines, alias, scalars = [], [], {}, []
        for k, (s, (_, _, _, given, _)) in enumerate(zip(st, self.calls)):
            names = {b: e for b, e in zip(s.given, given) if b in s.names}
            if sorted(names) != sorted(s.names):
                raise ValueError(f"the arguments of `{s.name}` are not all arguments of the model's function")
            args.append([names[b] for b in s.names])
            for f, field in s.fields if k else []:
                new = named(field, names)
                new = re.sub(r"\b(Entry|Row)\b", rf"{s.name}.\1", new)
                new = re.sub(r"\(Slice\.len (\w+)\)\.val", r"\1.val.length", new)
                mine = f"{s.name.lower()}_{f}"
                if any(re.search(rf"(?<![\w.]){re.escape(v)}(?!\w)", new) for v in bound) or mine in free or not re.search(r"\bs\.", new):
                    alias[(k, f)] = None
                elif new in [t for _, t in lines]:
                    alias[(k, f)] = next(n for n, t in lines if t == new)
                else:
                    alias[(k, f)] = mine
                    lines.append((mine, new))
        simple = lambda t: not re.search(r"∀|Steps|Entry|Row|Loaded|\.pc", t)
        scalars = [f"h.first.{f}" for f, t in st[0].fields if simple(t)] + [f"h.{n}" for n, t in lines if simple(t)]
        keep = sorted({2} | {int(n) for _, t in lines for n in re.findall(r"s\.get (\d+)#5", t)} - set(regs))
        if off is not None and 2 in regs:
            raise ValueError("the stack pointer is written between the stretches")
        number = lambda but=None: "(" + "".join(f"have := {x}; " for x in scalars if x != but) + "first | bv_omega | omega | scalar_tac)"
        out = []

        def constant(f, known):
            """The proof that a constant is where it is said to be."""
            was = next((h for g, h in known if g == f), None)
            return "first | (tidy; done) | (tidy; simp only [put_word_same]; done)" + (f" | (tidy; exact {was})" if was else "")

        def held(pad, key, known):
            """The proofs of what a result says of the state."""
            lines_ = [f"{pad}· {constant(f, known)}" for f in consts[key]]
            for (v, j, _, _), reg in zip(places[key], way[key]):
                lines_.append(f"{pad}· first | (tidy; done) | (tidy; exact hv{j}) | (tidy; rw [ht{j}]; exact hv{j}) | (tidy; simp only [put_word_same]; done)"
                              f" | (tidy; simp only [put_word_same]; exact hv{j}) | (tidy; simp only [put_word_same]; rw [ht{j}]; exact hv{j})"
                              f" | (tidy; rfl) | (tidy; simp only [put_word_same]; rfl) | (tidy; simp [put_word_same]; done) | (tidy; scalar_tac)")
            return lines_

        def holes(key):
            n = len(consts[key]) + len(places[key])
            return ", ".join(["_"] * len(places[key]) + ["rfl"] + ["?_"] * n)

        stores = lambda known: any(f[0] == "word" for f, _ in known)

        def leaf(pad, node, k, known):
            key = self.leaves.index(node)
            out.append(f"{pad}refine Gen.Returns.ok_iff.mpr ?_")
            out.append(f"{pad}walk_to {self.join:#x}#32")
            out.append(f"{pad}subst_vars")
            out.append(f"{pad}refine Leads.here ⟨by tidy, by wrote_since hc{k}, {into(key, holes(key))}⟩")
            out.extend(held(pad, key, known))

        def call(pad, node, cur, hb, hc, known):
            """Through one stretch, then on."""
            n = self.calls.index(node)
            s, pattern = st[n], node[1]
            one = pattern[0] if len(pattern) == 1 else f"r{n}"
            out.append(f"{pad}refine returns_then ({s.name}.called {' '.join(args[n])} {cur} {hb}) fun {one} u{n} hq{n} => ?_")
            if len(pattern) > 1:
                out.append(f"{pad}obtain ⟨{', '.join(v if v != '_' else f'_x{n}' for v in pattern)}⟩ := r{n}")
            out.append(f"{pad}obtain ⟨hpc{n}, hw{n}, hv{n}⟩ := hq{n}")
            out.append(f"{pad}try obtain ⟨hv{n}, ht{n}⟩ := hv{n}")
            if stores(known):
                out.append(f"{pad}have hc{n} : {wrote('s', f'u{n}')} := WroteIn.then (zs := {rlist}) {hc} (hw{n}.inside _ _) (by decide) (by decide)")
            else:
                out.append(f"{pad}have hc{n} : Wrote {rlist} s u{n} := Wrote.then (zs := {rlist}) {hc} hw{n} (by decide) (by decide)")
            out.append(f"{pad}have hload{n} : Loaded u{n}.mem entry code := hw{n}.1 ▸ {hb}.loaded")
            for g in keep:
                out.append(f"{pad}have hg{n}_{g} : u{n}.get {g}#5 = s.get {g}#5 := hc{n}.get (by decide)")
            now = []
            for i, (f, was) in enumerate(known):
                through = f"(hw{n}.word _)" if f[0] == "word" else f"(hw{n}.get (by decide))"
                out.append(f"{pad}have hk{n}_{i} : {says(f, 's', f'u{n}')} := {through}.trans {was}")
                now.append((f, f"hk{n}_{i}"))
            follow(pad, node[4], n, now)

        def follow(pad, node, k, known):
            """From behind stretch `k` to what the model does next."""
            if node[0] == "if":
                out.append(f"{pad}cases {node[1]}")
                out.append(f"{pad}· try simp only [Bool.false_eq_true, ↓reduceIte] at hv{k} ⊢")
                follow(pad + "  ", node[3], k, known)
                out.append(f"{pad}· try simp only [↓reduceIte] at hv{k} ⊢")
                follow(pad + "  ", node[2], k, known)
            elif node[0] == "leaf":
                leaf(pad, node, k, known)
            else:
                n = self.calls.index(node)
                s, facts = st[n], self.links[n]
                early = n in self.early
                w = f"w{n}"
                there = " ∧ ".join([f"{s.name}.Before {' '.join(args[n])} {w}", wrote("s", w, any(f[0] == "word" for f in facts))]
                                   + [says(f, "s", w) for f in facts])
                there = f"({there})"
                if early:
                    key = self.leaves.index(node[4])
                    put = {v: e for v, e in zip(node[1], s.empty()) if v != "_"}
                    gone = named(node[4][1], put)
                    there = f"({s.guard}.val.length = 0 ∧ Behind s {gone} {w}) ∨\n{pad}    {there}"
                out.append(f"{pad}have link{n} : Leads u{k} fun {w} =>\n{pad}    {there} := by")
                out.append(f"{pad}  walk_all {self.join:#x}#32, {s.start:#x}#32" if early else f"{pad}  walk_to {s.start:#x}#32")
                out.append(f"{pad}  all_goals (\n{pad}    subst_vars\n{pad}    refine Leads.here ?_\n{pad}    try beta_reduce\n{pad}    first")
                deep = pad + "       "
                if early:
                    out.append(f"{pad}    | (refine Or.inl ⟨?_, show Behind s {gone} _ from ⟨by tidy, by wrote_since hc{k}, {into(key, holes(key))}⟩⟩")
                    out.append(f"{deep}· {number()}")
                    out.extend(held(deep, key, known))
                    out[-1] += ")"
                fields = ", ".join(["by is_loaded", "by tidy"] + ["?_"] * len(s.fields))
                out.append(f"{pad}    | (refine {'Or.inr ' if early else ''}⟨⟨{fields}⟩, by wrote_since hc{k}{', ?_' * len(facts)}⟩")
                for f, _ in s.fields:
                    mine = alias[(n, f)]
                    alone = f"(tidy; done) | " + " | ".join(f"(tidy; exact hv{j})" for j in range(k + 1)) + f" | {number(f'h.{mine}' if mine else None)}"
                    if mine is None:
                        out.append(f"{deep}· first | {alone}")
                    else:
                        out.append(f"""{deep}· first
{deep}  | ((first | {alone}); trace "FREE {s.name.lower()}_{f}")
{deep}  | (tidy; exact h.{mine})
{deep}  | (tidy; simp only [Slice.len_val]; exact h.{mine})
{deep}  | exact Steps.of_eq h.{mine} (by tidy) (by tidy) rfl
{deep}  | (intro j hj; exact (h.{mine} j hj).of_word (fun a => by tidy; exact hc{k}.word a) (by tidy; exact hc{k}.1) (by tidy) rfl)""")
                for f in facts:
                    out.append(f"{deep}· {constant(f, known)}")
                out[-1] += "))"
                out.append(f"{pad}refine returns_after link{n} fun {w} hl{n} => ?_")
                now = [(f, f"hf{n}_{i}") for i, f in enumerate(facts)]
                got = "⟨" + ", ".join([f"hb{n}", f"hcw{n}"] + [h for _, h in now]) + "⟩"
                if early:
                    out.append(f"{pad}rcases hl{n} with ⟨hz{n}, he{n}⟩ | {got}")
                    out.append(f"{pad}· rw [{s.name.lower()}_empty {' '.join(args[n])} hz{n}]")
                    out.append(f"{pad}  refine Gen.Returns.bind (p := fun r => r = ({', '.join(s.empty())})) (Gen.Returns.ok_iff.mpr rfl) fun r hr => ?_")
                    out.append(f"{pad}  subst hr")
                    out.append(f"{pad}  exact Gen.Returns.ok_iff.mpr (Leads.here he{n})")
                    out.append(f"{pad}· skip")
                    pad += "  "
                else:
                    out.append(f"{pad}obtain {got} := hl{n}")
                call(pad, node, w, f"hb{n}", f"hcw{n}", now)

        out.append(f"  have hc : Wrote {rlist} s s := Wrote.none _ _")
        if off is not None:
            out.append("  have hclear := h.clear")
        call("  ", self.tree, "s", "h.first", "hc", [])

        empties = ""
        for n in sorted(self.early):
            s = st[n]
            empties += f"""/-- With an empty table the model's function returns what it gives its
loop to begin with. -/
theorem {s.name.lower()}_empty {s.binders} (hz : {s.guard}.val.length = 0) :
    {s.function} {' '.join(s.given)} = ok ({', '.join(s.empty())}) := by
  unfold {s.function} {s.function}_loop
  rw [loop.eq_1]
  simp [{s.function}_loop.body, hz]

"""
        given = [self.picked.get(n, n) for n, _ in self.params]
        params = " ".join(f"({n} : {t})" for n, t in self.params if n not in self.picked)
        mine = " ".join(n for n, _ in self.params if n not in self.picked)
        proven, post = enter.specification(self.function, given)
        short = self.function.split(".")[-1].capitalize()
        nl = "\n"
        return f"""{nl.join(f"import MC.Find.{image}.Before.{s.name}" for s in st)}
import MC.Find.Chain
import DeRTOS.Proofs.Kernel

/-!
# From {st[0].start:#x} to {self.join:#x}, against `{self.function}`

Written by `tools/chain.py`. The model's function calls {len(st)} functions
with a loop each: {", ".join(f"`{s.function}`" for s in st)}. The machine's code for
them is the stretches `{'`, `'.join(s.name for s in st)}` and the code between them,
which is followed here: its branches are decided by the results, and
where it passes a loop by because the table is empty, the model's
function returns what its loop began with.
-/

open MC MC.Image.{image}
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.{image}.Chain{short}

/-- At {st[0].start:#x}: what the first stretch asks for, and of what the later
ones ask for the lines that neither the code nor an earlier result makes
true. -/
structure Before {params} (s : State) : Prop where
  first : {st[0].name}.Before {' '.join(args[0])} s
{"".join(f"  {n} : {t}{nl}" for n, t in lines)}{f"  clear : Apart entry code.size {area('s')} 4{nl}" if off is not None else ""}
/-- Where the ways meet again: for each result of the model's function
what the machine holds, and of the state `s0` at {st[0].start:#x} the memory{" outside one word of the stack" if off is not None else ""}
and every register that nothing on the way writes. -/
def Behind (s0 : State) (r : {self.rtype}) (s : State) : Prop :=
  {behind("s0", "s", "r")}

{empties}set_option hygiene false in
/-- What the machine wrote since the first state, where `base` says it of
the state that a walk began in. -/
local macro "wrote_since " base:term : tactic => `(tactic| (
  (repeat (with_reducible first | refine WroteIn.jump ?_ _ | refine WroteIn.set ?_ (by decide) _ | refine WroteIn.put ?_ _ _ ?_ | refine Wrote.jump ?_ _ | refine Wrote.set ?_ (by decide) _))
  all_goals first | exact $base | exact Wrote.inside $base _ _ | (simp; done) | bv_omega))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
/-- Where the model's function returns a value, the machine gets from
{st[0].start:#x} to {self.join:#x} with that value. -/
theorem chain {params} (s : State) (h : Before {mine} s) :
    Gen.Returns ({self.function} {' '.join(given)}) fun r => Leads s (Behind s r) := by
  unfold {self.function}
  simp only []
{nl.join(out)}

section
open DeRTOS.Spec DeRTOS.Proofs

/-- With what is proven of the source (`{proven.split(".")[-1]}`). -/
theorem computes {params} (s : State) (h : Before {mine} s) :
    {self.function} {' '.join(given)} ⦃ r =>
      ({post}) ∧ Leads s (Behind s r) ⦄ :=
  meets ({proven} {' '.join(given)}) (chain {mine} s h)

end

#print axioms computes

end MC.Find.{image}.Chain{short}
"""


def main():
    image, program, function = sys.argv[1:4]
    picked = dict(a.split("=") for a in sys.argv[4:])
    _, code = outline.function(program, "dertos_trap")
    short = function.split(".")[-1].capitalize()
    module = f"MC/Find/{image}/Chain/{short}"
    try:
        chain = Chain(image, code, function, picked)
        ways = list(itertools.product(*(itertools.product(*(regs for _, _, _, regs in leaf)) for leaf in chain.places())))
    except ValueError as why:
        print(f"| `{function}` | | {why} |")
        sys.exit(1)
    enter.checked("MC/Find/Chain")
    for s in chain.stretches:
        enter.checked(f"MC/Find/{image}/Before/{s.name}")

    def said(lean):
        t = trial.Trial(module, lean)
        try:
            run = subprocess.run([HERE / "check.sh", module], capture_output=True, text=True, timeout=1800,
                                 env={**os.environ, "MC_OVER": t.over.name})
        except subprocess.TimeoutExpired:
            return None
        out = run.stdout + run.stderr
        if os.environ.get("CHAIN_LOG"):
            pathlib.Path(os.environ["CHAIN_LOG"]).write_text(lean + "\n-----\n" + out)
        return out if run.returncode == 0 and "error" not in out and "sorry" not in out else False

    def verdict(way):
        out = said(chain.text(way))
        if not out:
            return out, None, None
        free = set(re.findall(r"^FREE (\w+)$", out, re.M))
        lean = chain.text(way, free)
        if not said(lean):
            return False, None, None
        try:
            control = said(chain.text(way, free, wrong=True))
        except ValueError:
            control = "none"
        return True, lean, control

    show = lambda way: "; ".join(", ".join(f"{v} in {'the stack' if reg is None else REG[reg]}" for (v, _, _, _), reg in zip(leaf, regs)) or "-"
                                 for leaf, regs in zip(chain.places(), way))
    failed, proven = False, 0
    rows = []
    for way, (yes, lean, control) in zip(ways, trial.each(ways, verdict)):
        rows.append(f"| `{function}` | {' → '.join(s.name for s in chain.stretches)} | {chain.stretches[0].start:#x} to {chain.join:#x} | {show(way)} | "
                    f"{'proven' if yes else 'refused' if yes is False else 'not ended'} | "
                    f"{'' if not yes else 'none' if control == 'none' else 'refused' if control is False else 'not ended' if control is None else 'ACCEPTED'} |")
        print(rows[-1], flush=True)
        if yes:
            proven += 1
            file = HERE / f"lean/{module}.lean"
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_text(lean)
            failed |= control not in (False, "none")
    print("\n| Function | Stretches | From, to | Results in | Said by Lean | The wrong statement |\n|---|---|---|---|---|---|")
    print("\n".join(rows))
    sys.exit(failed or proven != 1)


if __name__ == "__main__":
    main()
