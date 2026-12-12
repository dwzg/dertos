"""What the kernel's entry does after the check of its state, up to where
the guard of the first arm of its `match` has decided: from where
`tools/onward.py` leaves the entry to the places where the entry goes on
after a function of the core that the compiler put into the guard.

    guard.py <Image> <program> <function>

`<function>` is the function of the model, as `config.stack_holds`. The
debug information gives its copy in the entry, the places of its
arguments there, and the layout of the tables it reads. A way ends where
the code that the stretch jumps to belongs to no line of the stretch: to
the line of the statement that holds the guard, or to none (line 0, code
that the compiler shares). The ways pass `memcpy` and the loops of the
entry by their theorems.

Three theorems: `idle` (no task ran: the number of the task is the value
that means none), `holds` (the machine goes where the function's result
says, against the model's function) and `computes` (the same, joined with
the function's specification); `guard` says both cases of the value kept
for the task that ran. Each says which registers and which bytes the code
wrote.

Lean is the judge: the places of the two results are tried both ways; the
file is kept if one is accepted, and the other must be refused.
"""
import json
import re
import sys

import enter
import hints
import onward
import outline
import reads
import whole

HERE = enter.HERE
REG = enter.REG
WORD = 2**32
LIMIT = 2000    # instructions followed on all ways together
SPEC = HERE.parent.parent / "proofs/DeRTOS/Proofs"


# Values in registers, as terms of the state at the start: a base and a
# constant added. A base is a register (`reg`), a word loaded from a value
# (`word`), a value shifted (`shl`), a sum of two values (`sum`), or a value
# that the tool does not follow (`?`, with where it was made).

def lean(v):
    base, c = v
    if base is None:
        return f"{c % WORD}#32"
    t = term(base)
    return t if c % WORD == 0 else f"{t} + {c % WORD}#32"


def term(b):
    if b[0] == "reg":
        return f"s.get {b[1]}#5"
    if b[0] == "word":
        return f"s.word ({lean(b[1])})"
    if b[0] == "shl":
        return f"{atom(lean(b[1]))} <<< {b[2]}"
    if b[0] == "sum":
        right = lean(b[2])
        return f"{lean(b[1])} + {right if atom(right) == right else f'({right})'}"
    raise ValueError("a value that the tool does not follow is used")


def atom(t):
    return t if re.fullmatch(r"s\.get \d+#5|s\.word \(.*\)|\d+#32", t) else f"({t})"


def known(v):
    return v[0] is None or "?" not in repr(v[0])


class Way:
    def __init__(self, at, regs=None, wrote=None, areas=None, none=None, bounds=None):
        self.at = at
        self.regs = dict(regs or {})
        self.wrote = set(wrote or ())
        self.areas = list(areas or [])
        self.none = none            # whether the task's register means none, where a branch said so
        self.bounds = dict(bounds or {})

    def fork(self, at):
        return Way(at, self.regs, self.wrote, self.areas, self.none, self.bounds)

    def get(self, name):
        n = REG.index(name)
        if n == 0:
            return (None, 0)
        return self.regs.get(n, (("reg", n), 0))

    def set(self, name, v):
        n = REG.index(name)
        if n:
            self.regs[n] = v
            self.wrote.add(n)

    def lose(self, ns, at):
        for n in ns:
            if n:
                self.regs[n] = (("?", at, n), 0)
                self.wrote.add(n)

    def step(self, a, op, args):
        """One instruction that only writes a register."""
        x = [p.strip() for p in args.split("#")[0].split(",")]
        num = lambda s: int(s, 0)
        if op == "li":
            v = (None, num(x[1]))
        elif op == "lui":
            v = (None, num(x[1]) << 12)
        elif op == "mv":
            v = self.get(x[1])
        elif op in ("addi", "addi4spn", "addi16sp"):
            rd, rs, imm = x if len(x) == 3 else (x[0], x[0], x[1])
            base, c = self.get(rs)
            v = (base, c + num(imm))
            x = [rd]
        elif op == "add":
            rd, p, q = x if len(x) == 3 else (x[0], x[0], x[1])
            (bp, cp), (bq, cq) = self.get(p), self.get(q)
            if bp is None:
                v = (bq, cp + cq)
            elif bq is None:
                v = (bp, cp + cq)
            else:
                v = (("sum", (bp, cp), (bq, cq)), 0)
            x = [rd]
        elif op == "slli":
            rd, rs, k = x if len(x) == 3 else (x[0], x[0], x[1])
            base, c = self.get(rs)
            v = (None, (c << num(k)) % WORD) if base is None else (("shl", (base, c), num(k)), 0)
            x = [rd]
        elif op in ("lw", "lwsp"):
            m = re.fullmatch(r"(-?\w+)\((\w+)\)", x[1])
            base, c = self.get(m.group(2))
            v = (("word", (base, c + num(m.group(1)))), 0)
        else:
            rd = outline.written(op, args)
            if rd:
                self.lose([REG.index(rd)], a)
            return
        self.set(x[0], v)


class Guard:
    def __init__(self, image, program, function):
        self.image, self.function = image, function
        self.short = whole.short(function)
        self.names = onward.CALLED[image]
        text = (HERE / f"lean/MC/Find/{image}/Onward.lean").read_text()
        m = re.search(r"theorem onward .*?\.jump 0x([0-9a-f]+)#32", text, re.S)
        if not m:
            raise ValueError("the theorem of `tools/onward.py` says no place where the entry goes on")
        self.start = int(m.group(1), 16)
        m = re.search(r"OrNone (\d+)#32", (HERE / f"lean/MC/Find/{image}/Resumed/Consistent.lean").read_text())
        self.none = int(m.group(1)) if m else None
        _, self.code = outline.function(program, enter.SYMBOL)
        self.at = {a: (op, args) for a, op, args in self.code}
        self.after = {a: b for (a, _, _), (b, _, _) in zip(self.code, self.code[1:])}
        self.images = onward.images(program)
        self.copy_entry = next(e for e, ns in self.images.items() if self.names["copy"] in ns)
        self.loops = self.counted()
        self.debug(program)
        self.find_ends()
        self.follow()
        self.model()

    # What the image and its debug information say.

    def counted(self):
        """The theorems of loops in the counted form, by where they begin."""
        text = (HERE / f"lean/MC/Proof/{self.image}Loops.lean").read_text()
        found = {}
        pattern = (r"^theorem (loop_[0-9a-f]+) \(k : Nat\) : ∀ t : State, Loaded t\.mem entry code → "
                   r"t\.pc = 0x([0-9a-f]+)#32 →\n\s+Steps \(t\.get (\d+)#5\) \(t\.get (\d+)#5\) (\d+) \(k \+ 1\) →\n"
                   r"\s+Apart entry code\.size \(t\.get (\d+)#5\) \((\d+) \* \(k \+ 1\)\) →\n"
                   r"\s+Leads t fun u => ∃ (.*?), u = (.*?)\.jump 0x([0-9a-f]+)#32 := by")
        for m in re.finditer(pattern, text, re.M):
            name, at, a, b, step, c, size, junk, state, out = m.groups()
            found[int(at, 16)] = dict(name=name, a=int(a), b=int(b), step=int(step), dst=int(c), size=int(size),
                                      junk=junk.split(), sets=[int(r_) for r_ in re.findall(r"\.set (\d+)#5", state)],
                                      exit=int(out, 16))
        return found

    def debug(self, program):
        dies = hints.dies(program)
        self.dies = dies
        copies = [d for d in dies.values() if d.tag == "DW_TAG_inlined_subroutine"
                  and (d.name() or "").endswith(whole.mangled(self.function)) and min(a for a, _ in d.ranges()) >= self.start]
        if not copies:
            raise ValueError(f"no copy of `{self.function}` after {self.start:#x}")
        self.sub = min(copies, key=lambda d: min(a for a, _ in d.ranges()))
        self.first = min(a for a, _ in self.sub.ranges())
        # The function the copy is in, and the line of the statement that
        # holds the call: the first line above it that is indented less.
        caller, depth = self.sub.parent, 0
        while caller.tag not in ("DW_TAG_inlined_subroutine", "DW_TAG_subprogram"):
            caller = caller.parent
        d = caller
        while d.tag != "DW_TAG_subprogram":
            depth += d.tag == "DW_TAG_inlined_subroutine"
            d = d.parent
        path = self.sub.attrs["DW_AT_call_file"].strip('"')
        call = self.call_line = int(self.sub.attrs["DW_AT_call_line"])
        lines = open(path).read().split("\n")
        indent = lambda s: len(s) - len(s.lstrip())
        k = call - 1
        while k > 0 and (not lines[k - 1].strip() or indent(lines[k - 1]) >= indent(lines[call - 1])):
            k -= 1
        self.statement = k
        # The line of the caller at every instruction (`None`: in another function).
        out = hints.run("llvm-symbolizer", f"--obj={program}", "--output-style=JSON", "--inlines",
                        *(hex(a) for a, _, _ in self.code))
        frames = {int(e["Address"], 16): list(reversed(e["Symbol"])) for e in json.loads(out)}
        # The caller is the function of that depth at the copy's first instruction.
        self.caller = frames[self.first][depth]["FunctionName"]
        self.line = {a: f[depth]["Line"] if len(f) > depth and f[depth]["FunctionName"] == self.caller else None
                     for a, f in frames.items()}

    def outside(self, a):
        """Code of no line of the stretch: of no line, of the statement that
        holds the call, of a line after the call, or of another function."""
        line = self.line.get(a)
        return a != self.start and (line in (0, None, self.statement) or line > self.call_line)

    def find_ends(self):
        """Where the ways first come to code of no line of the stretch; and
        of those, the ones whose code goes straight on to another, which a
        way passes."""
        ends, seen, todo = set(), set(), [self.start]
        while todo:
            a = todo.pop()
            while a not in seen:
                seen.add(a)
                if self.outside(a):
                    ends.add(a)
                    break
                if len(seen) > LIMIT or a not in self.at:
                    raise ValueError("the ways do not come to an end")
                op, args = self.at[a]
                if op in outline.BRANCH:
                    todo.append(outline.target(args))
                elif op == "j" or (op == "jal" and args.startswith("zero")):
                    a = outline.target(args)
                    continue
                elif op in ("jr", "ret", "mret") or (op == "jalr" and not args.startswith("ra")):
                    raise ValueError(f"a way returns or jumps away at {a:#x}")
                a = self.after[a]
        self.through = {}
        for e in ends:
            a = e
            for _ in range(8):
                op, args = self.at[a]
                if op in outline.BRANCH or op in outline.STORE or op in ("jal", "jalr", "jr", "ret", "mret") and \
                        not (op == "jal" and args.startswith("zero")):
                    break
                a = outline.target(args) if op in ("j", "jal") else self.after[a]
                if a in ends:
                    self.through[e] = a
                    break
        self.ends = sorted(ends - set(self.through))

    # Every way.

    def follow(self):
        self.ways, self.copies, self.passed, self.reads, self.loads = [], [], {}, set(), []
        todo, steps = [Way(self.start)], 0
        tid = self.tid_reg()
        while todo:
            w = todo.pop()
            while w.at not in self.ends:
                steps += 1
                if steps > LIMIT:
                    raise ValueError("the ways are too long")
                a = w.at
                if a in self.loops:
                    self.loop(w, self.loops[a], todo)
                    break
                op, args = self.at[a]
                if op in outline.BRANCH:
                    self.branch(w, a, op, args, tid, todo)
                    continue
                if op == "j" or (op == "jal" and args.startswith("zero")):
                    w.at = outline.target(args)
                    continue
                if op in ("jalr", "jal") and args.startswith("ra"):
                    self.call(w, a, args)
                    continue
                if op in outline.STORE:
                    m = re.fullmatch(r"\w+,(-?\d+)\((\w+)\)", args.split("#")[0].strip())
                    base, c = w.get(m.group(2))
                    if not known((base, c)):
                        raise ValueError(f"a store at {a:#x} that the tool does not place")
                    w.areas.append(((base, c + int(m.group(1))), {"sw": 4, "swsp": 4, "sh": 2, "sb": 1}[op]))
                elif op in ("lw", "lwsp"):
                    m = re.fullmatch(r"\w+,(-?\d+)\((\w+)\)", args.split("#")[0].strip())
                    base, c = w.get(m.group(2))
                    if base and base[0] == "reg":
                        self.reads.add((base[1], c + int(m.group(1))))
                    self.loads.append((base, c + int(m.group(1))))
                w.step(a, op, args)
                w.at = self.after[a]
            else:
                self.ways.append(w)

    def tid_reg(self):
        """The register that holds the number of the task, from the debug
        information."""
        for p in self.sub.children:
            if p.tag == "DW_TAG_formal_parameter":
                for _, pieces in self.locations(p):
                    if len(pieces) == 1 and pieces[0][0] == "reg":
                        return pieces[0][1]
        raise ValueError("no argument of the copy is a register")

    def branch(self, w, a, op, args, tid, todo):
        x = [p.strip() for p in args.split("<")[0].split(",")][:2]
        if op in ("beqz", "bnez"):
            x, op = [x[0], "zero"], op[:3]
        t = outline.target(args)
        vals = [(None, 0) if r_ == "zero" else w.get(r_) for r_ in x]
        taken, fall = w.fork(t), w
        fall.at = self.after[a]
        # The number of the task against the value that means none.
        for v, other in ((vals[0], vals[1]), (vals[1], vals[0])):
            if v == (("reg", tid), 0) and other[0] is None and self.none is not None and other[1] % WORD == self.none:
                if op in ("beq", "bne"):
                    taken.none, fall.none = (op == "beq"), (op != "beq")
        # A bound of the number: `c ≤ x` unsigned, taken or not.
        if op in ("bgeu", "bltu") and vals[0][0] is None and vals[1] == (("reg", tid), 0):
            c = vals[0][1] % WORD
            (taken if op == "bgeu" else fall).bounds[tid] = c + 1
        todo.append(taken)

    def call(self, w, a, args):
        entry = outline.target(args)
        if entry != self.copy_entry:
            raise ValueError(f"a call at {a:#x} of `{reads.Reads.called(args)}`, which the tool does not pass")
        dst, src, n = w.get("a0"), w.get("a1"), w.get("a2")
        if n[0] is not None or not known(dst) or not known(src):
            raise ValueError(f"a `memcpy` at {a:#x} that the tool does not place")
        self.copies.append((dst, src, n[1]))
        w.areas.append((dst, n[1]))
        w.lose([1, *onward.COPY_WRITES], a)
        w.regs[1] = (None, self.after[a])
        w.at = self.after[a]

    def loop(self, w, loop, todo):
        (ba, ca), (bb, cb) = w.get(REG[loop["a"]]), w.get(REG[loop["b"]])
        if ba != bb or (cb - ca) % loop["step"] or (cb - ca) // loop["step"] < 1:
            raise ValueError(f"the loop at {w.at:#x} is met with a count that the tool does not read")
        k = (cb - ca) // loop["step"] - 1
        dst = w.get(REG[loop["dst"]])
        if not known(dst):
            raise ValueError(f"the loop at {w.at:#x} stores to a place that the tool does not read")
        self.passed[w.at] = (loop, k)
        w.areas.append((dst, loop["size"] * (k + 1)))
        w.lose(loop["sets"], w.at)
        w.at = loop["exit"]
        todo.append(w)

    # The model's side.

    def locations(self, param):
        """Each entry of where the debug information puts an argument: its
        range and its pieces, each a register (`reg`), a word at a register
        and an offset (`at`), a constant (`const`) or a word loaded from
        there and widened (`load`)."""
        out = []
        for line in param.attrs.get("DW_AT_location", "").split("\n"):
            m = re.match(r"\(?(?:0x[0-9a-f]+: )?\[0x([0-9a-f]+), 0x([0-9a-f]+)\): (.*)", line.strip())
            if not m:
                continue
            pieces = []
            for part in re.split(r",?\s*DW_OP_piece 0x[0-9a-f]+", m.group(3).rstrip(")")):
                part = part.strip(" ,")
                if not part:
                    continue
                if r := re.fullmatch(r"DW_OP_reg(\d+) X\d+", part):
                    pieces.append(("reg", int(r.group(1))))
                elif r := re.fullmatch(r"DW_OP_breg(\d+) X\d+\+(\d+)", part):
                    pieces.append(("at", int(r.group(1)), int(r.group(2))))
                elif r := re.fullmatch(r"DW_OP_lit(\d+), DW_OP_stack_value", part):
                    pieces.append(("const", int(r.group(1))))
                elif r := re.fullmatch(r"DW_OP_breg(\d+) X\d+\+(\d+), DW_OP_deref_size 0x4, DW_OP_constu 0xffffffff, "
                                       r"DW_OP_and, DW_OP_stack_value", part):
                    pieces.append(("load", int(r.group(1)), int(r.group(2))))
                else:
                    pieces.append(("?",))
            out.append(((int(m.group(1), 16), int(m.group(2), 16)), pieces))
        return out

    def stable(self, pieces):
        """Pieces that say the same of the state at the start: registers
        that no way writes, words of the stack that no way writes."""
        written = set().union(*(w.wrote for w in self.ways))
        for p in pieces:
            if p[0] == "?" or p[0] == "reg" and p[1] in written:
                return False
            if p[0] in ("at", "load"):
                if p[1] in written:
                    return False
                if any(b == ("reg", p[1]) and (p[2] - c) % WORD < n or (c - p[2]) % WORD < 4
                       for w in self.ways for (b, c), n in w.areas):
                    return False
        return True

    def model(self):
        text = enter.MODEL.read_text()

        def body(f):
            at = max(text.find(f"\ndef {f}\n"), text.find(f"\ndef {f} "))
            end = min(x for x in (text.find("\n/--", at + 1), text.find("\ndef ", at + 1)) if x > 0)
            return text[at:end]
        own = body(self.function)
        self.called = sorted(set(re.findall(r"\b(config\.\w+|\w+\.\w+)\b(?= )", own.split(":= do", 1)[1])) & {
            f for f in re.findall(r"^def (\S+)", text, re.M)} - {self.function})
        every = own + "".join(body(f) for f in self.called)
        kinds, self.rtype = whole.header(self.function)
        self.kinds = kinds
        params = {p.name(): p for p in self.sub.children if p.tag == "DW_TAG_formal_parameter"}
        self.args, self.facts, self.tables, same = [], [], {}, {}
        for name, kind in kinds.items():
            p = params.get(name)
            choices = [pieces for _, pieces in self.locations(p)] if p else []
            pieces = next((x for x in choices if self.stable(x)), None)
            if pieces is None:
                raise ValueError(f"the debug information puts `{name}` nowhere that the start says")
            key = repr(pieces)
            if key in same:
                self.args.append(same[key])
                continue
            same[key] = name
            self.args.append(name)
            if kind.startswith("Slice "):
                element = kind.split()[1]
                ptr, length = (self.piece(x) for x in pieces)
                struct = element.split(".")[-1]
                layout = next(d for d in self.dies.values() if d.tag == "DW_TAG_structure_type"
                              and d.attrs.get("DW_AT_name", "").strip('"') == struct and "DW_AT_byte_size" in d.attrs)
                size = int(layout.attrs["DW_AT_byte_size"], 16)
                places = {c.name(): int(c.attrs["DW_AT_data_member_location"], 16) for c in layout.children
                          if c.tag == "DW_TAG_member"}
                fields = re.search(rf"^structure {re.escape(element)} where\n((?:  .*\n)+)", text, re.M).group(1)
                read = [(f, t) for f, t in re.findall(r"^  (\w+) : (\S+)$", fields, re.M) if re.search(rf"\.{f}\b", every)]
                if any(t not in ("Std.Usize", "Std.U32") for _, t in read):
                    raise ValueError(f"a field of `{struct}` that the tool does not read")
                says = [f"(s.word ({ptr} + BitVec.ofNat 32 ({size} * j)" + (f" + {places[f]}#32" if places[f] else "")
                        + f")).toNat = {name}.val[j].{f}.val" for f, _ in read]
                self.tables[name] = dict(ptr=ptr, size=size, fields=[f for f, _ in read])
                self.facts.append((f"hlen_{name}", f"{name}.val.length = {length}" if length.isdigit()
                                   else f"({length}).toNat = {name}.val.length"))
                self.facts.append((f"h{name}", f"∀ j (h : j < {name}.val.length),\n      " + " ∧\n      ".join(says)))
            elif kind in ("Std.Usize", "Std.U32"):
                if pieces[0][0] != "reg" or len(pieces) != 1:
                    raise ValueError(f"`{name}` is not in a register")
                self.tid = name
            elif kind == "Std.U64":
                if pieces[0][0] != "load":
                    raise ValueError(f"`{name}` is not a word of the stack")
                self.facts.append((f"h{name}", f"{name}.val = ({self.piece(pieces[0])}).toNat"))
            else:
                raise ValueError(f"an argument of type `{kind}`, which the tool does not read")
        # The order in which the model indexes its tables, and with what.
        self.index = re.findall(r"let (\w+) ← Slice\.index_usize (\w+) ([\w.]+)", own)

    @staticmethod
    def piece(p):
        if p[0] == "reg":
            return f"s.get {p[1]}#5"
        if p[0] == "at":
            return f"s.word (s.get {p[1]}#5" + (f" + {p[2]}#32" if p[2] else "") + ")"
        if p[0] == "load":
            return f"s.word (s.get {p[1]}#5" + (f" + {p[2]}#32" if p[2] else "") + ")"
        if p[0] == "const":
            return str(p[1])
        raise ValueError("a piece that the tool does not read")


def place_of(b, off):
    return lean((("reg", b), off))


ROW = lambda b: (b and b[0] == "sum" and b[1][1] == 0 and b[2][1] == 0 and b[1][0][0] == "shl"
                and b[1][0][1][1] == 0 and b[1][0][1][0][0] == "reg" and b[2][0][0] == "reg")


def member(k):
    m = "List.mem_cons_self .."
    for _ in range(k):
        m = f"List.mem_cons_of_mem _ ({m})"
    return m


def shifts(x, index):
    """A sum of shifts of `index`, as the code makes the place of a row:
    the shifts in order, or `None`."""
    if x[1] != 0:
        return None
    b = x[0]
    if b[0] == "shl" and b[1] == index:
        return [b[2]]
    if b[0] == "sum":
        left, right = shifts(b[1], index), shifts(b[2], index)
        return left + right if left is not None and right is not None else None
    return None


def spoken(ks):
    """The sum of shifts of `c`, as the walk writes it."""
    return " + ".join(f"c <<< {k}" for k in ks)


class Text:
    """The theorems, from what `Guard` found."""

    def __init__(self, g):
        self.g = g
        tid_reg = g.tid_reg()
        self.tid_reg = tid_reg
        some = [w for w in g.ways if not w.none]
        none = [w for w in g.ways if w.none]
        if not none or any(w.none is None for w in g.ways if w.at in {v.at for v in none}):
            raise ValueError("no way, or not only the way, where no task ran comes to one place")
        self.idle_end = {w.at for w in none}
        if len(self.idle_end) != 1:
            raise ValueError("the ways where no task ran end in more than one place")
        self.idle_end = self.idle_end.pop()
        self.some_ends = sorted({w.at for w in some})
        if len(self.some_ends) != 2:
            raise ValueError(f"the ways where a task ran end in {len(self.some_ends)} places, not two")
        # The rows of the records: the number of the task, shifted, added to a register.
        rows = {a[0][0] for w in some for a in w.areas if ROW(a[0][0])}
        if len(rows) > 1:
            raise ValueError("stores into rows of more than one table")
        self.row = None
        if rows:
            b = rows.pop()
            r_, k, base = b[1][0][1][0][1], b[1][0][2], b[2][0][1]
            if r_ != tid_reg:
                raise ValueError("a row that the number of the task does not name")
            counts = {w.bounds.get(tid_reg) for w in some if any(ROW(a[0][0]) for a in w.areas)}
            if len(counts) != 1 or None in counts:
                raise ValueError("the rows of the records have no bound that a branch says")
            self.row = dict(reg=r_, shift=k, base=base, stride=2**k, rows=counts.pop())
        self.areas_some = self.areas([a for w in some for a in w.areas])
        self.areas_none = self.areas([a for w in none for a in w.areas])
        self.regs_some = sorted(set().union(*(w.wrote for w in some)) - {0, 2})
        self.regs_none = sorted(set().union(*(w.wrote for w in none)) - {0, 2})
        self.windows()

    def areas(self, found):
        """The areas written, joined, as terms of the start."""
        by = {}
        for (base, c), n in found:
            by.setdefault(base, []).append((c % WORD, n))
        out = []
        for base, parts in by.items():
            parts.sort()
            joined = []
            for c, n in parts:
                if joined and c <= joined[-1][0] + joined[-1][1]:
                    joined[-1] = (joined[-1][0], max(joined[-1][1], c + n - joined[-1][0]))
                else:
                    joined.append((c, n))
            for c, n in joined:
                out.append((base, c, n))
        return out

    def place(self, base, c):
        """An area's first byte, as the statement says it."""
        if ROW(base):
            r = self.row
            return f"s.get {r['base']}#5 + {c}#32 + BitVec.ofNat 32 ({r['stride']} * {self.g.tid}.val)"
        return lean((base, c))

    def windows(self):
        g = self.g
        spans = {}
        for base, c, n in self.areas_some + self.areas_none:
            if ROW(base):
                continue
            if base[0] != "reg":
                raise ValueError("a store through a pointer that the tool does not place")
            spans.setdefault(base[1], []).append((c, n, True))
        for b, c in g.reads:
            spans.setdefault(b, []).append((c % WORD, 4, False))
        self.win = {}
        for b, parts in spans.items():
            signed = [((c + WORD // 2) % WORD - WORD // 2, n, x) for c, n, x in parts]
            lo, hi = min(c for c, _, _ in signed), max(c + n for c, n, _ in signed)
            self.win[b] = dict(lo=lo, hi=hi, wrote=any(x for _, _, x in signed), text=f"({place_of(b, lo)}) {hi - lo}")
        if self.row:
            r = self.row
            offs = [(c, n) for base, c, n in self.areas_some if ROW(base)]
            lo, hi = min(c for c, _ in offs), max(c + n for c, n in offs)
            if hi - lo > r["stride"] or r["base"] in self.win:
                raise ValueError("records wider than their rows, or in a window of their own register")
            self.win[r["base"]] = dict(lo=lo, hi=lo + r["stride"] * r["rows"], wrote=True,
                                       text=f"({place_of(r['base'], lo)}) ({r['stride']} * {r['rows']})")
        # Areas read through words loaded from memory: what `memcpy` copies
        # from, and the model's tables.
        self.pointers = []
        for dst, src, n in g.copies:
            if src[0] and src[0][0] == "word":
                text = (lean(src), n)
                if text not in [(p, m) for _, p, m in self.pointers]:
                    self.pointers.append((f"from{len(self.pointers)}", *text))
        for name, t in g.tables.items():
            self.pointers.append((name, t["ptr"], f"({t['size']} * {name}.val.length)"))

    def hyps(self):
        g = self.g
        out = [("hload", "Loaded s.mem entry code"),
               ("hcopy", f"Loaded s.mem Image.{g.names['copy']}.entry Image.{g.names['copy']}.code"),
               ("hpc", f"s.pc = {g.start:#x}#32")]
        out += g.facts
        bases = sorted(self.win)
        for b in bases:
            out.append((f"fit{b}", f"(s.get {b}#5).toNat + {self.win[b]['hi']} < 2 ^ 32"))
            if self.win[b]["lo"] < 0:
                out.append((f"room{b}", f"{-self.win[b]['lo']} ≤ (s.get {b}#5).toNat"))
        written = [b for b in bases if self.win[b]["wrote"]]
        for b in written:
            out.append((f"code{b}", f"Apart entry code.size {self.win[b]['text']}"))
            out.append((f"copy{b}", f"Apart Image.{g.names['copy']}.entry Image.{g.names['copy']}.code.size {self.win[b]['text']}"))
        self.pairs = [(b1, b2) for i, b1 in enumerate(bases) for b2 in bases[i + 1:]]
        out += [(f"apart{b1}_{b2}", f"Apart {self.win[b1]['text']} {self.win[b2]['text']}") for b1, b2 in self.pairs]
        self.ptr_facts = []
        for name, ptr, n in self.pointers:
            for b in written:
                self.ptr_facts.append((f"{name}_{b}", name, b))
                out.append((f"{name}_{b}", f"Apart ({ptr}) {n} {self.win[b]['text']}"))
        # Copies of more than 15 bytes between places that do not lie alike
        # by the code alone.
        self.alsos = []
        for dst, src, n in g.copies:
            if n < 16:
                continue
            (db, dc), (sb, sc) = dst, src
            if db == sb and (dc - sc) % 4 == 0:
                continue
            if ROW(db) and self.row["stride"] % 4:
                raise ValueError("rows whose places do not lie alike")
            d = lean(((("reg", self.row["base"]), 0)[0] if ROW(db) else db, dc))
            fact = f"({lean(src)}).toNat % 4 = ({d}).toNat % 4"
            if fact not in [f for _, f in self.alsos]:
                self.alsos.append((f"also{len(self.alsos)}", fact))
        out += self.alsos
        return out
    def table_rows(self):
        """For each table the model indexes, in its order: the shifts with
        which the code makes the place of a row, from the loads of the copy,
        and the fact that says what the index is."""
        g = self.g
        out = []
        for k, (bound, table, index) in enumerate(g.index):
            t = g.tables[table]
            ptr = next((v for v in g.loads if v[0] and v[0][0] == "sum" and lean(v[0][2]) == t["ptr"]), None)
            if ptr is None:
                raise ValueError(f"no load from a row of `{table}`")
            x = ptr[0][1]
            first = x[0]
            while first[0] == "sum":
                first = first[1][0]
            ks = shifts(x, first[1]) if first[0] == "shl" else None
            if not ks or sum(2**s_ for s_ in ks) != t["size"]:
                raise ValueError(f"the rows of `{table}` are not made as the layout says")
            if index in g.args:
                if first[1] != (("reg", self.tid_reg), 0):
                    raise ValueError(f"the rows of `{table}` are not named by `{index}`")
                fact = "htid"
            else:
                var, field = index.split(".")
                j = next(i for i, (b_, _, _) in enumerate(g.index) if b_ == var)
                fact = f"e{j}_{field}"
            out.append(dict(table=table, shifts=ks, fact=fact, index=index, size=t["size"]))
        return out

    def model_term(self, index, rows):
        """An index of the model as a number."""
        g = self.g
        if index in g.args:
            return f"{index}.val"
        var, field = index.split(".")
        j = next(i for i, (b, _, _) in enumerate(g.index) if b == var)
        return f"({rows[j]['table']}.val[{self.model_term(rows[j]['index'], rows)}]'i{j}).{field}.val"

    def chain(self, rows, k, pad, finish):
        """The facts of the tables, one index of the model at a time, then
        what closes the goal."""
        if k == len(rows):
            return finish(pad)
        g = self.g
        r = rows[k]
        t = g.tables[r["table"]]
        written = [b for b in sorted(self.win) if self.win[b]["wrote"]]
        names = [f"e{k}_{f}" for f in t["fields"]]
        got = f"have {names[0]}" if len(names) == 1 else f"obtain ⟨{', '.join(names)}⟩"
        apart = [f"a{k}_{b}" for b in written]
        text = f"{pad}by_cases i{k} : {self.model_term(r['index'], rows)} < {r['table']}.val.length\n"
        text += f"{pad}· {got} := h{r['table']} _ i{k}\n"
        text += "".join(f"{pad}  have a{k}_{b} := MC.Find.Apart.row {r['table']}_{b} i{k}\n" for b in written)
        text += f"{pad}  rw [row{k} _ _ _ {r['fact']}] at {' '.join(names + apart)}\n"
        text += self.chain(rows, k + 1, pad + "  ", finish) + "\n"
        text += f"{pad}· " + finish(pad + "  ").lstrip()
        return text

    def spec(self):
        """The module, binders and the statement of the function's
        specification, with the arguments put in."""
        g = self.g
        for path in sorted(SPEC.glob("*.lean")):
            text = path.read_text()
            m = re.search(rf"theorem {re.escape(g.short)}_spec (.*?) :\n\s*{re.escape(g.function)} (.*?)⦃ r =>\n?\s*(.*?) ⦄",
                          text, re.S)
            if m:
                names = [n for group in re.findall(r"\(([^():]+) :", m.group(1)) for n in group.split()]
                said = " ".join(m.group(3).split())
                for n, a in zip(names, g.args):
                    said = re.sub(rf"(?<![\w.]){n}(?![\w])", a, said)
                return f"DeRTOS.Proofs.{path.stem}", said
        raise ValueError(f"no specification `{g.short}_spec`")

    def file(self, true, false, wrong=False):
        g = self.g
        hyps = self.hyps()
        rows = self.table_rows()
        module, said = self.spec()
        unique = list(dict.fromkeys(g.args))
        params = " ".join(f"({n} : {g.kinds[n]})" for n in unique)
        idle_params = " ".join(f"({n} : {g.kinds[n]})" for n in unique if n != g.tid)
        call = f"{g.function} {' '.join(g.args)}"
        binders = "\n    ".join(f"({n} : {ty})" for n, ty in hyps)
        names = " ".join(n for n, _ in hyps)
        fits = " ".join(n for n, _ in hyps if n.startswith(("fit", "room")))
        alsos = " ".join(n for n, _ in self.alsos)
        written = [b for b in sorted(self.win) if self.win[b]["wrote"]]
        r = self.row
        R = self.tid_reg
        some_areas = "[" + ", ".join(f"({self.place(b_, c)}, {n})" for b_, c, n in self.areas_some) + "]"
        none_areas = "[" + ", ".join(f"({self.place(b_, c)}, {n})" for b_, c, n in self.areas_none) + "]"
        regs = lambda rs: "[" + ", ".join(f"{x}#5" for x in rs) + "]"
        stops = ", ".join(f"{a:#x}#32" for a in sorted({*g.ends, g.copy_entry, *g.passed}))
        # The side conditions of `memcpy` and the loop, from the windows.
        sides = [f"(constructor <;> (clear * - {fits}; bv_omega))"]
        for b in written:
            sides.append(f"(refine Apart.of_part code{b} ?_; clear * - {fits} hin; bv_omega)")
            sides.append(f"(refine Apart.of_part copy{b} ?_; clear * - {fits} hin; bv_omega)")
        for name, _, _ in self.ptr_facts:
            sides.append(f"(refine Apart.part (Apart.symm {name} (by decide)) ?_ ?_ <;> (clear * - {fits} hin; first | decide | bv_omega))")
        for b1, b2 in self.pairs:
            x = f"apart{b1}_{b2}"
            sides.append(f"(refine Apart.of_part (Apart.part {x} ?_ ?_) ?_ <;> (clear * - {fits} hin; first | decide | bv_omega))")
            sides.append(f"(refine Apart.of_part (Apart.part (Apart.symm {x} (by decide)) ?_ ?_) ?_ <;> (clear * - {fits} hin; first | decide | bv_omega))")
        sides.append(f"(clear * - {fits} hin {alsos}; bv_omega)")
        sides.append("(unfold Steps; clear * -; bv_omega)")
        beside = "".join(f"\n    | {x}" for x in sides)
        # A word that the code reads, which nothing on the way wrote.
        facts = [f"apart{b1}_{b2}" for b1, b2 in self.pairs] + [f"(Apart.symm apart{b1}_{b2} (by decide))" for b1, b2 in self.pairs]
        facts += [f"a{k}_{b_}" for k in range(len(rows)) for b_ in written]
        outs = "".join(f"\n  | (refine Apart.{f} {x} ?_ ?_ <;> ((try simp only [hrow]); clear * - {fits} hin; bv_omega))"
                       for x in facts for f in ("word_out", "put_out"))
        n_areas = max(len(self.areas_some), len(self.areas_none))

        def wrote(name, clear):
            alts = []
            for k in range(n_areas):
                for lemma, args in (("put", "_ _"), ("copy", "_ _ _"), ("patch", "_ _ _")):
                    alts.append(f"((with_reducible refine WroteAll.{lemma} ?_ {args} ({member(k)}) ?hb); case hb => ((try simp only [hrow]); clear * - {clear}; bv_omega))")
            return (f"""set_option hygiene false in
local macro "{name}" : tactic => `(tactic| repeat (first
  | with_reducible exact WroteAll.none _ _ _
  | with_reducible refine WroteAll.jump ?_ _
  | ((with_reducible refine WroteAll.set ?_ ?hr _); case hr => decide)""" + "".join(f"\n  | {x}" for x in alts) + "))")

        def finish(pad):
            return (f"{pad}try simp (disch := outside) only [State.put_word_ne, State.copy_word_ne, State.patch_word_ne] at *\n"
                    f"{pad}close")
        leaf = f"""arrive
        refine ⟨?_, ?_⟩
        · simp only [State.jump_pc]
{self.chain(rows, 0, "          ", finish)}
        · wrote_some"""
        blocks = []
        sizes = sorted({n for _, _, n in g.copies})
        alts = "\n            | ".join(f"(refine Leads.then ({g.names['copy']}.memcpy_bytes _ {n} ?hload ?hpc ?hn ?hfit ?hct ?hap ?hal) ?_\n               case hn => (tidy; done))" for n in sizes)
        blocks.append(f"""ways_at {g.copy_entry:#x}#32 => (
          unname
          first
            | {alts}
          case hload => is_loaded
          case hpc => (simp only [State.jump_pc]; rfl)
          case hfit => beside
          case hct => beside
          case hap => beside
          case hal => (right; beside)
          rintro u ⟨{", ".join(f"m{x}" for x in onward.COPY_WRITES)}, rfl⟩
          settle
          all_goals walk_all {stops})""")
        for at, (loop, k) in sorted(g.passed.items()):
            blocks.append(f"""ways_at {at:#x}#32 => (
          unname
          refine Leads.then ({g.image}Loops.{loop["name"]} {k} _ ?hl ?hp ?hs ?ha) ?_
          case hl => is_loaded
          case hp => tidy
          case hs => beside
          case ha => beside
          rintro u ⟨{", ".join(loop["junk"])}, rfl⟩
          settle
          all_goals walk_all {stops})""")
        ways = "\n        ".join(blocks)
        go = f"""walk_all {stops}
      iterate {2 * (len(g.copies) + len(g.passed))} (
        {ways})
      all_goals (
        {leaf})"""
        hrow = (f"""have hrow : ∀ d, s.get {R}#5 <<< {r['shift']} + (s.get {r['base']}#5 + d) =
          s.get {r['base']}#5 + d + BitVec.ofNat 32 ({r['stride']} * {g.tid}.val) := by
        intro d; rw [← htid]; clear * -; bv_omega
      """ if r else "")
        row_lemmas = "".join(f"""theorem row{k} (c b : Word) (n : Nat) (h : c.toNat = n) :
    b + BitVec.ofNat 32 ({x['size']} * n) = {spoken(x['shifts'])} + b := by
  subst h; bv_omega

""" for k, x in enumerate(rows))
        A, B = (false, true) if wrong else (true, false)
        post = f"Reached (if r then {A:#x}#32 else {B:#x}#32) {regs(self.regs_some)} {some_areas} s u"
        idle_post = f"Reached {self.idle_end:#x}#32 {regs(self.regs_none)} {none_areas} s u"
        unfold = " ".join([g.function, *g.called])
        some_idle_binder = f"(hnone : s.get {R}#5 = {g.none}#32)"
        return f"""import MC.Proof.{g.image}Loops
import MC.Find.{g.image}.Onward
import MC.Find.Twice
import MC.Find.Frame
import MC.Find.Meets
import {module}

/-!
# From the end of `check` to where the guard of the entry's `match` has decided

Written by `tools/guard.py`. From {g.start:#x}, where the theorem of
`tools/onward.py` leaves the entry, the code saves the registers of the
task that ran, if one did, and calls `{g.short}` of the core, which the
compiler put into the guard. `idle`: where no task ran (the register of the
task holds {g.none}), the machine comes to {self.idle_end:#x}. `holds`: where a
task ran, it comes to {true:#x} if the model's `{g.short}` answers true and to
{false:#x} if false. `computes` joins that with `{g.short}_spec`; `guard`
says both cases of the number kept for the task that ran. Each says which
registers and which bytes the code wrote.
-/

set_option linter.unusedVariables false
set_option maxRecDepth 8000
set_option maxHeartbeats 64000000

open MC MC.Image.{g.image} MC.Proof
open Aeneas Aeneas.Std dertos_core dertos_core.config DeRTOS.Spec

namespace MC.Find.{g.image}.Guard

{row_lemmas}set_option hygiene false in
/-- A side condition of a call or the loop, from the windows. -/
local macro "beside" : tactic => `(tactic| first
  | (tidy; done)
  | ((try tidy); (try simp only [hrow]); first{beside}))

set_option hygiene false in
/-- A word that the code reads, which nothing on the way wrote. -/
local macro "outside" : tactic => `(tactic| first
  | (constructor <;> (clear * - {fits}; bv_omega)){outs}
  | fail)

{wrote("wrote_some", f"{fits} hin")}

{wrote("wrote_none", fits)}

set_option hygiene false in
/-- What is left of a way once the model's result and the words read are known. -/
local macro "close" : tactic => `(tactic| (
  try simp only [BitVec.lt_def, BitVec.le_def, BitVec.toNat_add, Nat.not_lt, Nat.not_le, BitVec.toNat_eq] at *
  repeat' (split at *)
  all_goals (try simp only [BitVec.toNat_ofNat, BitVec.reduceXOr, BitVec.reduceAnd, BitVec.zero_xor,
    BitVec.and_zero, BitVec.zero_and, decide_eq_true_eq, BitVec.reduceEq, BitVec.lt_def, BitVec.toNat_add, Nat.not_lt] at *)
  all_goals (first | rfl | (exfalso; omega) | (simp only [Bool.false_eq_true, Bool.true_eq_false, not_true_eq_false, not_false_eq_true] at *; done))))

/-- Where no task ran. -/
theorem idle {idle_params} (s : State) {some_idle_binder}
    {binders} :
    Leads s fun u => {idle_post} := by
  walk_all {stops}
  all_goals (
    arrive
    refine ⟨?_, ?_⟩
    · simp only [State.jump_pc]
    · wrote_none)

#print axioms idle

/-- Where a task ran: the machine goes where the model's result says. -/
theorem holds {params} (s : State) (hsome : s.get {R}#5 ≠ {g.none}#32) (htid : (s.get {R}#5).toNat = {g.tid}.val)
    {binders} :
    Gen.Returns ({call}) fun r => Leads s fun u => {post} := by
  unfold {unfold}
  repeat' first
    | simp only [bind_ok, lift, eq_self, Bool.true_eq_false, Bool.false_eq_true]
    | split
    | (with_reducible refine Gen.Returns.bind (index_returns _ _) fun _ hb => ?_
       obtain ⟨hb, rfl⟩ := hb)
  all_goals (
    first
      | (refine Gen.Returns.bind (add_returns _ _) fun i3 hi3 => Gen.Returns.ok_iff.mpr ?_)
      | refine Gen.Returns.ok_iff.mpr ?_
    simp only [UScalar.lt_equiv, UScalar.le_equiv, Nat.not_lt, Nat.not_le, U32.cast_U64_val_eq, Slice.len_val, Slice.length] at *
    by_cases hin : {g.tid}.val < {r['rows'] if r else 0}
    · {hrow}{go}
    · {go})

#print axioms holds

/-- The same, joined with the specification of `{g.short}`. -/
theorem computes {params} (s : State) (hsome : s.get {R}#5 ≠ {g.none}#32) (htid : (s.get {R}#5).toNat = {g.tid}.val)
    {binders} :
    {call} ⦃ r => ({said}) ∧ Leads s fun u => {post} ⦄ :=
  MC.Find.meets (DeRTOS.Proofs.{g.short}_spec {' '.join(g.args)}) (holds {' '.join(unique)} s hsome htid {names})

#print axioms computes

/-- Both cases of the number kept for the task that ran. -/
theorem guard {idle_params} (current : Option Std.Usize) (s : State)
    (hcur : OrNone {g.none}#32 (s.get {R}#5) current)
    {binders} :
    match current with
    | none => Leads s fun u => {idle_post}
    | some {g.tid} => {call} ⦃ r => ({said}) ∧ Leads s fun u => {post} ⦄ := by
  cases current with
  | none => exact idle {' '.join(n for n in unique if n != g.tid)} s hcur {names}
  | some {g.tid} => exact computes {' '.join(unique)} s hcur.1 hcur.2 {names}

#print axioms guard

end MC.Find.{g.image}.Guard
"""


def main():
    image, program, function = sys.argv[1:4]
    module = f"MC/Find/{image}/Guard"
    print("| Theorem | From, to | Said by Lean | The places of the two results swapped |\n|---|---|---|---|")
    try:
        g = Guard(image, program, function)
        x = Text(g)
        # Where a task ran whose number names no record, the model answers
        # false: the end of those ways is where false goes on.
        unsaved = {w.at for w in g.ways if not w.none and not any(ROW(a[0][0]) for a in w.areas)}
        false = unsaved.pop() if len(unsaved) == 1 else x.some_ends[0]
        first = (next(e for e in x.some_ends if e != false), false)
        orders = [first, first[::-1]]
        texts = [x.file(*o) for o in orders]
    except ValueError as why:
        print(f"| `{image}` | | {why} | |")
        sys.exit(1)
    for (true, false), text in zip(orders, texts):
        if reads.accepted(module, text):
            wrong = reads.control(module, x.file(true, false, wrong=True))
            print(f"| `guard` | {g.start:#x} to {x.idle_end:#x}, {true:#x} (true), {false:#x} (false) | proven | {wrong} |")
            sys.exit(wrong == "ACCEPTED")
    print(f"| `guard` | {g.start:#x} | refused both ways | |")
    sys.exit(1)


if __name__ == "__main__":
    main()
