"""What the kernel's entry does after the check of its state: from where
`tools/reads.py` leaves it to where a function of the shell that the
compiler put into the entry ends.

    onward.py <Image> <program> <Image of the read> <function>

From the place where the entry goes on after `kernel.consistent`, the
tool follows the code on every way to the end of the copy of `<function>`
(the debug information says where that is), and writes a theorem: the
machine comes there, in the state in which it began but for some
registers and some bytes, with the bytes that `memcpy` copied on the way
equal to those it copied from; or it enters the board's halt with one of
the reasons that the code gives it. It passes `memcpy`, the read of a
value kept twice, `images_intact` and the loops of the entry by their
theorems. What those assume is assumed of the state at the start: for
the areas at a constant distance from a register, of one window around
them for each register.

Where the theorem of `tools/reads.py` says that the code before left the
memory as it was, or names the words of the stack that it wrote, the
tool joins the two (`continues`): from the reads of the check's
arguments to the end of `<function>` or a halt, with the registers that
the reads' theorem names the value of and that this code leaves alone
holding that value at the end.

Lean is the judge: the file is kept if it is accepted, and the same
statement with one byte more copied must be refused.
"""
import re
import subprocess
import sys
import tempfile

import enter
import hints
import outline
import reads

HERE = enter.HERE
REG = enter.REG
WORD = 2**32
# The images of the functions that a way calls, and the theorems of the
# calls, for each kernel's entry.
CALLED = {
    "KernelTrap": {"copy": "KernelMemcpy", "check": "Kernel", "calls": "KernelCalls"},
    "IpcTrap": {"copy": "IpcMemcpy", "check": "IpcCheck", "calls": "IpcCalls"},
}
# What `memcpy_bytes` leaves set, and `images_passed` (with its frame of
# 32 bytes below the stack pointer).
COPY_WRITES = [5, 6, 11, 12, 13, 14, 15, 16, 17]
CHECK_WRITES = [1, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31]
LIMIT = 4000    # instructions followed on all ways together
LOST = ("?", 0)


def place(base, off):
    off %= WORD
    if base is None:
        return f"{off:#x}#32"
    return f"s.get {base}#5" + (f" + {off}#32" if off else "")


def bare(name):
    """A function's name without its arguments of type and its path."""
    while (shorter := re.sub(r"<[^<>]*>", "", name)) != name:
        name = shorter
    return name.split("::")[-1]


def images(program):
    """The images of `lean/MC/Image/` whose bytes are in `program` where
    they say, by where each begins."""
    sections = subprocess.run(["riscv64-elf-objdump", "-h", program], capture_output=True, text=True, check=True).stdout
    base = next(int(l.split()[3], 16) for l in sections.splitlines() if l.split()[1:2] == [".text"])
    with tempfile.NamedTemporaryFile() as out:
        subprocess.run(["riscv64-elf-objcopy", "-O", "binary", "-j", ".text", program, out.name], check=True)
        text = out.read()
    found = {}
    for path in sorted((HERE / "lean/MC/Image").glob("*Bytes.lean")):
        lean = path.read_text()
        m = re.search(r"def entry : Word := 0x([0-9a-f]+)#32", lean)
        if not m or "def code" not in lean:
            continue
        entry = int(m.group(1), 16)
        code = bytes(int(b, 16) for b in re.findall(r"0x([0-9a-f]{2})\b", lean.split("def code")[1]))
        if text[entry - base:entry - base + len(code)] == code:
            found.setdefault(entry, set()).add(path.name.removesuffix("Bytes.lean"))
    return found


def groups(text):
    """The groups in brackets at the top of `text`, in order."""
    out, depth, start = [], 0, 0
    for k, c in enumerate(text):
        if c == "(":
            depth += 1
            if depth == 1:
                start = k + 1
        elif c == ")":
            depth -= 1
            if depth == 0:
                out.append(text[start:k])
    return out


class Loop:
    """A theorem of the loops file that begins at the straight code before
    a loop, at one state `t`: where, what it assumes, what it leaves."""

    def __init__(self, name, binders, statement):
        self.name = name
        self.binders = [(n.strip(), ty.strip()) for n, _, ty in (g.partition(" : ") for g in groups(binders))]
        self.start = int(re.search(r"0x([0-9a-f]+)#32", dict(self.binders)["hpc"]).group(1), 16)
        head = statement.split(", u =")[0]
        self.patches = [(a, int(n)) for a, n in re.findall(r"\.patch \(([^()]*)\) \((\d+)\) f\d+", statement)]
        self.sets = [int(x) for x in re.findall(r"\.set (\d+)#5 j\d+", statement)]
        self.junk = len(head.split()) - 1 - (" p" in head)
        self.place = head.endswith(" p")
        places = re.findall(r"p = 0x([0-9a-f]+)#32", statement) if self.place else \
            re.findall(r"\.jump 0x([0-9a-f]+)#32", statement)
        self.exits = [int(p, 16) for p in places]


def loops_of(image):
    text = (HERE / f"lean/MC/Proof/{image}Loops.lean").read_text()
    found = {}
    for m in re.finditer(r"^theorem (loop_[0-9a-f]+) \(t : State\) (.*?) :\n    Leads t fun u => (.*?) := by$",
                         text, re.M | re.S):
        loop = Loop(m.group(1), m.group(2), m.group(3))
        found[loop.start] = loop
    return found


class Way:
    """Where one way is, and what its registers hold, as terms of the
    start."""

    def __init__(self, at, held=None, bases=(), last=None):
        self.at, self.v, self.bases = at, enter.Values(), set(bases)
        self.v.held = dict(held or {})
        # The call or loop passed last (its address), or the start.
        self.last = at if last is None else last

    def fork(self, at):
        return Way(at, self.v.held, self.bases, self.last)

    def value(self, reg):
        """A register as a register of the start and a constant added, or a
        constant; `None` if the tool cannot say it so."""
        base, c = self.v.get(reg)
        if base is None:
            return None, c % WORD
        m = re.fullmatch(r"s\.get (\d+)#5", base)
        return (int(m.group(1)), c % WORD) if m else None

    def term(self, reg):
        term = enter.Values.term(self.v.get(reg))
        return None if "?" in term else term

    def lose(self, regs):
        for n in regs:
            if n:
                self.v.held[REG[n]] = LOST


class Rest:
    """The theorem of a part, from a loop after which every way ends, seen
    by the theorem that uses it as a loop's theorem is: what it assumes of
    the state `t` at its start, what it writes, where it goes."""

    def __init__(self, part):
        self.part = part
        self.name = f"rest_{part.start:x}"
        self.start = part.start
        to_t = lambda text: re.sub(r"\bs\.", "t.", text)
        self.binders = [(n, to_t(ty)) for n, ty in part.hyps()[0]]
        self.patches = [(to_t(place(b, o)), n) for b, o, n in part.areas]
        self.sets = sorted(part.regs - {0, 2})
        self.exits, self.place = [part.end], False
        self.junk = len(part.areas) + len(self.sets)
        self.halts = part.halts


class Onward:
    """The code from where the entry goes on to the end of the copy of the
    function, on every way."""

    def __init__(self, image, program, read_image, function):
        self.image, self.read_image, self.function = image, read_image, function
        self.names = CALLED[image]
        resumed = (HERE / f"lean/MC/Find/{image}/Resumed/Consistent.lean").read_text()
        m = re.search(r"u\.pc = 0x([0-9a-f]+)#32 ∧ (?:Wrote|WroteIn|WroteAll) ", resumed)
        if not m:
            raise ValueError("the reads' theorem says no place where the entry goes on")
        self.start, self.whole = int(m.group(1), 16), True
        _, self.code = outline.function(program, enter.SYMBOL)
        self.at = {a: (op, args) for a, op, args in self.code}
        self.after = {a: b for (a, _, _), (b, _, _) in zip(self.code, self.code[1:])}
        self.images = images(program)
        self.loops = loops_of(image)
        self.end = self.end_of(program)
        read = (HERE / f"lean/MC/Find/{image}/Resumed/Read.lean").read_text()
        h = re.search(r"u\.pc = 0x([0-9a-f]+)#32 ∧ u\.get (\d+)#5 = (\d+)#32", read)
        self.read_halt = (int(h.group(1), 16), int(h.group(2)), int(h.group(3)))
        self.rests = {}
        self.follow()
        # A loop after which every way comes to the end or the halt is the
        # start of a theorem of its own: one proof of all the ways would carry
        # the whole state on each of them, which takes more memory and time
        # than the machine has.
        for at in sorted(self.passed):
            if self.quiet(at):
                part = Onward.__new__(Onward)
                part.__dict__.update({k: v for k, v in self.__dict__.items()
                                      if k in ("image", "read_image", "function", "names", "code", "at",
                                               "after", "images", "loops", "end", "read_halt")})
                part.start, part.whole, part.rests = at, False, {}
                part.follow()
                self.rests[at] = Rest(part)
        if self.rests:
            self.follow()

    def end_of(self, program):
        """Where the copy of the function ends: the one end of a range of
        its instructions in the debug information that is not a call of the
        halt and is not followed by code that goes straight to the halt."""
        name = re.compile(rf"{len(self.function)}{self.function}Cs[0-9A-Za-z]+_\d+\w+$")
        copies = [d for d in hints.dies(program).values() if d.tag == "DW_TAG_inlined_subroutine"
                  and name.search(d.name() or "") and any(a >= self.start for a, _ in d.ranges())]
        if len(copies) != 1:
            raise ValueError(f"{len(copies)} copies of `{self.function}` after {self.start:#x}, not one")
        ends = set()
        for a, b in copies[0].ranges():
            last = max(x for x in self.at if x < b)
            op, args = self.at[last]
            if op == "jalr" and "Board4halt" in self.called(args) or reads.Reads.halt_from(self, b):
                continue
            ends.add(b)
        if len(ends) != 1:
            raise ValueError(f"the copy of `{self.function}` ends at {len(ends)} places")
        return ends.pop()

    called = staticmethod(reads.Reads.called)

    def entry_of(self, name):
        return next(e for e, names in self.images.items() if name in names)

    def follow(self):
        """Every way from the start: the areas and registers written, the
        calls and loops passed, the halts."""
        self.areas, self.regs, self.halts = [], set(), set()
        self.copy = self.check = self.read = None
        self.passed, self.loaded, self.before_check = {}, set(), set()
        # What comes next after each call or loop, on some way: another
        # call or loop, the end, or the halt (`None`).
        self.next = {}
        todo, steps = [Way(self.start)], 0
        while todo:
            w = todo.pop()
            while w.at != self.end:
                steps += 1
                if steps > LIMIT:
                    raise ValueError("the ways are too long")
                a = w.at
                if a in self.rests:
                    self.loop(w, self.rests[a], todo)
                    break
                if a in self.loops:
                    self.loop(w, self.loops[a], todo)
                    break
                if a not in self.at:
                    raise ValueError(f"a way leaves the code at {a:#x}")
                op, args = self.at[a]
                if op in outline.BRANCH:
                    todo.append(w.fork(outline.target(args)))
                    w.at = self.after[a]
                elif op == "j" or (op == "jal" and args.startswith("zero")):
                    w.at = outline.target(args)
                elif op in ("jalr", "jal") and args.startswith("ra,"):
                    if self.call(w, a, args):
                        break
                elif op in ("jr", "ret", "mret", "jalr", "jal"):
                    raise ValueError(f"a way returns or jumps away at {a:#x}")
                elif op in outline.STORE:
                    m = re.fullmatch(r"\w+,(-?\d+)\((\w+)\)", args.split("#")[0].strip())
                    held = m and w.value(m.group(2))
                    if not held or held[0] is None:
                        raise ValueError(f"a store at {a:#x} that the tool does not place")
                    self.add_area(w, held[0], held[1] + int(m.group(1)), {"sw": 4, "swsp": 4, "sh": 2, "sb": 1}[op])
                    w.at = self.after[a]
                else:
                    r_ = outline.written(op, args)
                    if not w.v.step(op, args) and r_ and r_ != "zero":
                        w.lose([REG.index(r_)])
                    if r_ and r_ != "zero":
                        self.regs.add(REG.index(r_))
                    w.at = self.after[a]
            else:
                self.passes(w, self.end)

    def passes(self, w, to):
        """A way that comes from its last call or loop to `to`."""
        if w.last == to:
            return
        self.next.setdefault(w.last, set()).add(to)
        w.last = to

    def quiet(self, at):
        """Whether every way from the call or loop at `at` (or the start)
        comes to the end or the halt, with no call or loop between, which
        would need what the walk learns on its way."""
        return self.next.get(at, set()) <= {self.end, None}

    def add_area(self, w, base, off, n):
        """An area written, joined to the one before if it goes on from it."""
        w.bases.add(base)
        off %= WORD
        if self.areas and self.areas[-1][0] == base and (self.areas[-1][1] + self.areas[-1][2]) % WORD == off:
            b, o, m = self.areas.pop()
            self.areas.append((b, o, m + n))
        elif not any(b == base and (off - o) % WORD + n <= m for b, o, m in self.areas):
            self.areas.append((base, off, n))

    def call(self, w, a, args):
        """A call: `True` if the way ends there, in the halt."""
        entry, symbol = outline.target(args), reads.Reads.called(args)
        here = self.images.get(entry, set())
        self.regs.add(1)
        if "Board4halt" not in symbol:
            self.passes(w, entry)
        if "Board4halt" in symbol:
            reason = w.value("a2")
            if not reason or reason[0] is not None:
                raise ValueError(f"the reason of the halt at {a:#x} is not a constant")
            self.halts.add((entry, 12, reason[1]))
            self.passes(w, None)
            return True
        if self.names["copy"] in here:
            dst, src, n = w.value("a0"), w.value("a1"), w.value("a2")
            if not (dst and src and n) or n[0] is not None or dst[0] is None or src[0] is None:
                raise ValueError(f"a `memcpy` at {a:#x} that the tool does not place")
            if self.copy and self.copy != (dst, src, n[1]):
                raise ValueError("two copies")
            self.copy = (dst, src, n[1])
            self.add_area(w, dst[0], dst[1], n[1])
            self.loaded.add(self.names["copy"])
            w.lose(COPY_WRITES)
            self.regs |= set(COPY_WRITES)
        elif self.read_image in here:
            self.read = entry
            self.loaded.add(self.read_image)
            self.halts.add(self.read_halt)
            self.next.setdefault(entry, set()).add(None)
            w.lose([12, 13])
            self.regs |= {12, 13}
        elif self.names["check"] in here:
            table, count = w.term("a0"), w.term("a1")
            if not table or not count or w.value("sp") != (2, 0):
                raise ValueError(f"a call of `images_intact` at {a:#x} that the tool does not place")
            if self.check and self.check != (table, count):
                raise ValueError("two checks of the images")
            self.check = (table, count)
            self.before_check |= w.bases
            self.add_area(w, 2, -32, 32)
            self.loaded.add(self.names["check"])
            w.lose(CHECK_WRITES)
            self.regs |= set(CHECK_WRITES)
        else:
            raise ValueError(f"a call at {a:#x} of `{symbol}`, which the tool does not pass")
        w.v.held["ra"] = (None, self.after[a])
        w.at = self.after[a]
        return False

    def instance(self, w, text):
        """A term of the loop's state `t`, said of the start."""
        def one(m):
            held = w.value(REG[int(m.group(1))])
            if not held or held[0] is None:
                raise ValueError(f"the loop at {w.at:#x} needs `{REG[int(m.group(1))]}`, which the tool does not place")
            return place(held[0], held[1] + int(m.group(2) or 0))
        return re.sub(r"t\.get (\d+)#5(?: \+ (\d+)#32)?", one, text)

    def loop(self, w, loop, todo):
        said = []
        for name, ty in loop.binders:
            if name in ("hpc", "hload"):
                continue
            if ty.startswith("Loaded t.mem Image."):
                self.loaded.add(re.search(r"Image\.(\w+)\.entry", ty).group(1))
            else:
                said.append(self.instance(w, ty))
        if loop.start in self.passed and self.passed[loop.start][1] != said:
            raise ValueError(f"the loop at {loop.start:#x} is met with other values")
        self.passed[loop.start] = (loop, said)
        self.passes(w, loop.start)
        for a, n in loop.patches:
            m = re.fullmatch(r"s\.get (\d+)#5(?: \+ (\d+)#32)?", self.instance(w, a))
            if not m:
                raise ValueError(f"an area of the loop at {loop.start:#x} that the tool does not place")
            self.add_area(w, int(m.group(1)), int(m.group(2) or 0), n)
        self.regs |= set(loop.sets)
        if isinstance(loop, Rest):
            self.halts |= loop.halts
            self.next.setdefault(loop.start, set()).add(None)
        for p in loop.exits:
            v = w.fork(p)
            v.lose(loop.sets)
            todo.append(v)

    # The statement.

    def windows(self):
        """For each register that areas are at a constant distance from,
        the window around them: those written, those that a loop's
        assumption names, the bytes copied from; and whether it is written."""
        spans = {}
        for base, off, n in self.areas:
            spans.setdefault(base, []).append((off, n, True))
        for _, said in self.passed.values():
            for ty in said:
                for b, c, n in re.findall(r"\(s\.get (\d+)#5(?: \+ (\d+)#32)?\) (\d+)\b", ty):
                    spans.setdefault(int(b), []).append((int(c or 0), int(n), False))
        if self.copy:
            (sb, so), n = self.copy[1], self.copy[2]
            spans.setdefault(sb, []).append((so, n, False))
        out = {}
        for base, parts in spans.items():
            signed = [((o + WORD // 2) % WORD - WORD // 2, n, wrote) for o, n, wrote in parts]
            out[base] = (min(o for o, _, _ in signed), max(o + n for o, n, _ in signed), any(x for _, _, x in signed))
        return out

    def hyps(self):
        """What the theorem assumes of the state at its start, and the
        pairs of windows that lie apart."""
        windows = self.windows()
        bases = sorted(windows)
        written = [b for b in bases if windows[b][2]]
        loaded = sorted(self.loaded)
        window = {b: f"({place(b, windows[b][0])}) {windows[b][1] - windows[b][0]}" for b in bases}
        hyps = [("hload", "Loaded s.mem entry code")]
        hyps += [(f"hl{k}", f"Loaded s.mem Image.{n}.entry Image.{n}.code") for k, n in enumerate(loaded)]
        hyps.append(("hpc", f"s.pc = {self.start:#x}#32"))
        for b in bases:
            lo, hi, _ = windows[b]
            hyps.append((f"fit{b}", f"(s.get {b}#5).toNat + {hi} < 2 ^ 32"))
            if lo < 0:
                hyps.append((f"room{b}", f"{-lo} ≤ (s.get {b}#5).toNat"))
        for b in written:
            hyps.append((f"code{b}", f"Apart entry code.size {window[b]}"))
            hyps += [(f"code{b}_{k}", f"Apart Image.{n}.entry Image.{n}.code.size {window[b]}") for k, n in enumerate(loaded)]
        pairs = [(b1, b2) for i, b1 in enumerate(bases) for b2 in bases[i + 1:]]
        hyps += [(f"apart{b1}_{b2}", f"Apart {window[b1]} {window[b2]}") for b1, b2 in pairs]
        # What the loops assume besides, that the windows do not give.
        extra = []
        for _, said in self.passed.values():
            for ty in said:
                if not (ty.startswith("Apart ") or re.fullmatch(r"\d+ ≤ \(s\.get \d+#5\)\.toNat", ty)
                        or re.fullmatch(r"\(s\.get \d+#5(?: \+ \d+#32)?\)\.toNat \+ \d+ < 2 \^ 32", ty)) \
                        and ty not in extra:
                    extra.append(ty)
        hyps += [(f"also{k}", ty) for k, ty in enumerate(extra)]
        if self.check:
            table, count = self.check
            hyps.append(("hregions", f"{self.names['calls']}.Regions s (s.get 2#5 - 32#32) ({table}) ({count}).toNat"))
            # The table of regions is none of what is written before the check reads it.
            hyps += [(f"table{b}", f"Apart ({table}) (20 * ({count}).toNat) {window[b]}") for b in sorted(self.before_check)]
        return hyps, pairs

    def ending(self):
        """Where the ways end: the areas written, the registers, the state,
        the halt and its reasons."""
        areas = [(place(b, o), n) for b, o, n in self.areas]
        regs = sorted(self.regs - {0, 2})
        names = [f"f{k}" for k in range(len(areas))] + [f"j{r_}" for r_ in regs]
        state = "s"
        for (a, n), f in zip(areas, names):
            state = f"({state}.patch ({a}) {n} {f})"
        for r_ in regs:
            state = f"({state}.set {r_}#5 j{r_})"
        halts = {(e, r_) for e, r_, _ in self.halts}
        if len(halts) != 1:
            raise ValueError("the ways end in more than one call of the halt")
        (halt, why_reg), = halts
        reasons = sorted({why for _, _, why in self.halts})
        return areas, regs, names, state, halt, why_reg, reasons

    def theorem(self, name, wrong=False):
        hyps, pairs = self.hyps()
        areas, regs, names, state, halt, why_reg, reasons = self.ending()
        stops = {*self.passed, halt, self.end}
        if self.copy:
            stops.add(self.entry_of(self.names["copy"]))
        if self.read:
            stops.add(self.read)
        if self.check:
            stops.add(self.entry_of(self.names["check"]))
        places = ", ".join(f"{a:#x}#32" for a in sorted(stops))

        def walk(at):
            """The walk from the call or loop at `at` (or the start): one that
            forgets what it learns where nothing after needs it."""
            return f"walk_{'forgetting' if self.quiet(at) else 'all'} {places}"
        blocks = []
        if self.copy:
            n = self.copy[2]
            blocks.append((self.entry_of(self.names["copy"]), f'''refine Leads.then ({self.names["copy"]}.memcpy_bytes _ {n} (by is_loaded)
        (by simp only [State.jump_pc]; rfl) (by tidy) (by first | (tidy; done) | (tidy; bv_omega)) (by beside)
        (by tidy; constructor <;> bv_omega) (by tidy; right; bv_omega)) ?_
      rintro u ⟨{", ".join(f"m{r_}" for r_ in COPY_WRITES)}, rfl⟩
      settle'''))
        if self.read:
            blocks.append((self.read, f'''refine Leads.then (MC.Find.{self.image}.Read.read _ (by is_loaded) (by side)) ?_
      rintro u ⟨hyes, hno⟩
      rcases either hyes hno with ⟨n12, n13, rfl⟩ | ⟨hpc', hwhy⟩
      rotate_left
      · unname
        exact Leads.here (Or.inr ⟨hpc', by simp only [hwhy]; decide⟩)
      clear hyes hno
      settle'''))
        if self.check:
            calls = self.names["calls"]
            # Where the table of regions lies, as arithmetic, only where it is
            # needed: a plain fact about a distance in the context makes every
            # branch that the walk cannot decide take minutes.
            facts = "".join(f"have := table{b}.after; have := table{b}.before; " for b in sorted(self.before_check))
            blocks.append((self.entry_of(self.names["check"]), f'''refine Leads.then ({calls}.images_passed _ (by is_loaded) (by simp only [State.jump_pc]; rfl) ?_) ?_
      · unname
        simp (disch := first | (constructor <;> bv_omega) | fail) only [State.copy_word_ne, State.put_word_ne]
        tidy
        exact {calls}.Regions.kept (by {facts}unmoved) hregions
      rintro u ⟨g0, {", ".join(f"g{r_}" for r_ in CHECK_WRITES)}, rfl⟩
      settle'''))
        for start, (loop, _) in sorted(self.passed.items()):
            args = " ".join("(by is_loaded)" if n_ == "hload" or ty.startswith("Loaded ")
                            else "(by tidy)" if n_ == "hpc" else "(by beside)" for n_, ty in loop.binders)
            junk = ", ".join(f"k{k}" for k in range(loop.junk))
            if isinstance(loop, Rest):
                blocks.append((start, f'''refine Leads.then ({loop.name} _ {args}) ?_
      rintro u (⟨{junk}, rfl⟩ | ⟨hpc', hwhy⟩)
      rotate_left
      · unname
        exact Leads.here (Or.inr ⟨hpc', {self.why(len({x for _, _, x in loop.halts}), "hwhy")}⟩)
      settle'''))
                continue
            exits = " | ".join(["rfl"] * len(loop.exits))
            pattern = (f"⟨{junk}, p, rfl, {exits if len(loop.exits) == 1 else f'({exits})'}⟩" if loop.place
                       else f"⟨{junk}, rfl⟩")
            blocks.append((start, f'''refine Leads.then ({self.image}Loops.{loop.name} _ {args}) ?_
      rintro u {pattern} <;> settle'''))
        ways = "\n".join(f'''    ways_at {a:#x}#32 => (
      {b}
      all_goals {walk(a)})''' for a, b in blocks)
        # `arrive` may have made what a halt says `True` already.
        halted = ("    | (refine Or.inr ?_; first | decide"
                  + "".join(f" | exact ⟨rfl, {self.reason(k, len(reasons))}⟩" for k in range(len(reasons))) + ")")
        binders = "\n    ".join(f"({n_} : {ty})" for n_, ty in hyps)
        frame = (f"only_wrote ([{', '.join(f'{r_}#5' for r_ in regs)}] : List Reg) in "
                 f"[{', '.join(f'({a}, {n_})' for a, n_ in areas)}]")
        halt_said = " ∨ ".join(f"u.get {why_reg}#5 = {x}#32" for x in reasons)
        head = f'''theorem {name} (s : State)
    {binders} :
    Leads s fun u =>'''
        proof = f'''  {walk(self.start)}
  iterate 8 (
{ways})
  all_goals (arrive; first
{halted}
    | exact Or.inl ⟨{", ".join("_" for _ in names)}, by
        {frame}'''
        if not self.copy:
            return f'''{head}
      (∃ {" ".join(names)}, u = {state}.jump {self.end:#x}#32) ∨
      (u.pc = {halt:#x}#32 ∧ ({halt_said})) := by
{proof}⟩)
'''
        (db, do), (sb, so), n = self.copy
        dst, src = place(db, do), place(sb, so)
        apart = "".join(f"\n        have := apart{b1}_{b2}.after\n        have := apart{b1}_{b2}.before" for b1, b2 in pairs)
        said = n + 1 if wrong else n
        return f'''{head}
      (∃ {" ".join(names)}, u = {state}.jump {self.end:#x}#32 ∧
        ∀ i, i < {said} → u.mem ({dst} + BitVec.ofNat 32 i) = s.mem ({src} + BitVec.ofNat 32 i)) ∨
      (u.pc = {halt:#x}#32 ∧ ({halt_said})) := by
{proof}, by
        intro i hi
        have : (BitVec.ofNat 32 i).toNat = i := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega){apart}
        try simp only [State.jump_mem, State.set_mem]
        repeat (first
          | rw [State.patch_mem, passed _ _ (by bv_omega)]
          | rw [State.put_mem_ne _ _ (by bv_omega)]
          | rw [State.copy_mem, if_pos (by bv_omega)])
        congr 1
        bv_omega⟩)
'''

    def joined(self):
        """The theorem from where the reads of the check's arguments begin:
        `resumes` of `tools/reads.py`, then `onward` where it goes on. `None`
        and why, where the reads' theorem says no more of the memory than
        that an area may have changed, which can hold what `onward` needs,
        or writes a register that `onward`'s assumptions name."""
        path = HERE / f"lean/MC/Find/{self.image}/Resumed/Consistent.lean"
        text = path.read_text()
        m = re.search(r"theorem resumes (.*?) \(s : State\) \(h : Before (.*?) s\) :\n    Leads s fun u =>\n"
                      r"      \((.*?) →\n        u\.pc = 0x[0-9a-f]+#32 ∧ (Wrote|WroteIn|WroteAll) \[(.*?)\] (.*?)s u"
                      r"((?: ∧ u\.get \d+#5 = (?:\d+#32|s\.word \([^()]*\)))*)\) ∧", text, re.S)
        if not m:
            return None, "the reads' theorem is not of the form the tool knows"
        params, args, cond, kind, wrote, stored, held = m.groups()
        if kind == "WroteIn":
            return None, "the reads' theorem lets an area of the stack change as a whole, and this theorem reads words in it"
        # Areas that the reads may have written: words of the stack.
        stored = re.findall(r"\((s\.get 2#5(?: \+ \d+#32)?), (\d+)\)", stored) if kind == "WroteAll" else []
        if kind == "WroteAll" and not stored:
            return None, "the reads' theorem writes areas that are not words of the stack"
        consts = {int(r_): int(v) % WORD for r_, v in re.findall(r"u\.get (\d+)#5 = (\d+)#32", held)}
        # Every register the reads' theorem says the value of, in its order;
        # where `onward` leaves one alone, it holds the value at the end.
        said = [(int(r_), v) for r_, v in re.findall(r"u\.get (\d+)#5 = (\d+#32|s\.word \([^()]*\))", held)]
        ns = re.search(r"^namespace (\S+)", text, re.M).group(1)
        opens = " ".join(o for line in re.findall(r"^open (.*)$", text, re.M) for o in line.split()
                         if o not in ("MC",) and not o.startswith("MC."))

        def known(ty):
            """A type said of the start, with the registers that the reads
            leave at constants put in."""
            def one(mm):
                return f"{(consts[int(mm.group(1))] + int(mm.group(2) or 0)) % WORD:#x}#32"
            pattern = "|".join(str(r_) for r_ in consts) or "x"
            return re.sub(rf"s\.get ({pattern})#5(?: \+ (\d+)#32)?", one, ty)
        hyps, _ = self.hyps()
        binders, given, carried = [], [], []
        before = [int(x) for x in re.findall(r"(\d+)#5", wrote)]
        mentioned = {int(r_) for _, ty in hyps for r_ in re.findall(r"s\.get (\d+)#5", ty)}
        if mentioned & set(before) - set(consts):
            return None, "the reads write a register that this theorem's assumptions name"
        kept_regs = sorted(mentioned - set(before) - set(consts) - {2})
        for r_ in kept_regs:
            carried.append(f"have e{r_} : v.get {r_}#5 = s.get {r_}#5 := hw.get (by decide)")
        same_regs = "".join(f"e{r_}, " for r_ in kept_regs)
        # Where the reads wrote words of the stack: what lies apart from
        # the window of the stack pointer, and every word that the
        # statement reads, is carried across.
        areas_text = lambda: "\n".join([
            "simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]",
            "repeat' apply And.intro", "all_goals bv_omega"])
        if stored:
            window = next(re.fullmatch(r"Apart entry code\.size \((.*)\) (\d+)", ty).groups() for n_, ty in hyps if n_ == "code2")
            apart = {re.match(r"Apart Image\.(\w+)\.entry", ty).group(1): n_ for n_, ty in hyps
                     if n_.startswith("code2_")}
            table = next(n_ for n_, ty in hyps if n_.startswith("table") and ty.endswith(f"({window[0]}) {window[1]}"))
            words = sorted({w for _, ty in hyps for w in re.findall(r"s\.word \((s\.get 2#5(?: \+ \d+#32)?)\)", ty)})
            carried.append(f"have hwin : WroteIn [{wrote}] ({window[0]}) {window[1]} s v := hw.within (by\n  "
                           + areas_text().replace("\n", "\n  ") + ")")
            for i, w in enumerate(words):
                carried.append(f"have hk{i} : v.word ({w}) = s.word ({w}) := hw.word _ (by\n  "
                               + areas_text().replace("\n", "\n  ") + ")")
            word_rw = "".join(f"hk{i}, " for i in range(len(words)))
            moved = lambda h_, image: f"({h_}.wrote_in hwin {apart[image] if image else 'code2'})"
        else:
            word_rw = "hw.word, "
            moved = lambda h_, image: f"(by rw [hw.1]; exact {h_})"
        for n_, ty in hyps:
            ty2 = known(ty)
            image = re.match(r"Loaded s\.mem Image\.(\w+)\.entry", ty)
            image = image.group(1) if image else None
            if n_ == "hload":
                given.append(moved("h.loaded", None))
            elif n_ == "hpc":
                given.append("hpc")
            elif image == self.read_image:
                given.append(moved("h.read", image))
            elif ty.startswith("Loaded "):
                binders.append((n_, ty2))
                given.append(moved(n_, image))
            elif n_ == "hregions":
                binders.append((n_, ty2))
                same = ("fun x hx => hwin.1 x (by have := " + table + ".after; have := " + table + ".before; bv_omega)"
                        if stored else "fun x _ => by rw [hw.1]")
                given.append(f"(by simp only [e2, {word_rw.rstrip(', ')}]; exact {self.names['calls']}.Regions.kept ({same}) hregions)")
            elif "s." not in ty2 and n_.startswith(("fit", "room")):
                given.append(f"(by simp only [{', '.join(f'h{r_}' for r_ in consts)}]; decide)")
            else:
                binders.append((n_, ty2))
                given.append(f"(by simp only [e2, {same_regs}{''.join(f'h{r_}, ' for r_ in consts)}{word_rw}BitVec.reduceAdd]; exact {n_})")
        areas, regs, names, _, halt, why_reg, reasons = self.ending()
        areas = [(known(a), n_) for a, n_ in areas]
        areas += [(a, int(n_)) for a, n_ in stored if (a, int(n_)) not in areas]
        if stored:
            pattern = " | ".join("rfl" for _ in stored)

            def member(k):
                m_ = "List.mem_cons_self .."
                for _ in range(k):
                    m_ = f"List.mem_cons_of_mem _ ({m_})"
                return m_
            places = [areas.index((a, int(n_))) for a, n_ in stored]
            first_part = (f"(hw.more (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; "
                          f"rcases hp with {pattern}; exacts [{', '.join(member(k) for k in places)}]))")
            copied = ("simp only [e2] at this\n        rw [this]\n        exact hw.1 _ fun p hp => by\n"
                      "          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp\n"
                      f"          rcases hp with {pattern} <;> (dsimp only; bv_omega)")
        else:
            first_part = "(hw.all _)"
            copied = "simp only [e2, hw.1] at this\n        exact this"
        carried_text = "".join("\n    " + c.replace("\n", "\n    ") for c in carried)
        every = sorted(set(before) | set(regs))
        still = [(r_, v) for r_, v in said if r_ not in regs]
        still_said = "".join(f" ∧\n          u.get {r_}#5 = {v}" for r_, v in still)
        still_proofs = "".join(
            f"\n      · rw [hu]; simp only [State.jump_get, State.set_get, State.patch_get, BitVec.reduceEq, ↓reduceIte]; exact h{r_}"
            for r_, _ in still)
        still_holes = "".join(", ?_" for _ in still)
        (db, do), (sb, so), n = self.copy
        dst, src = place(db, do), place(sb, so)
        halt_said = " ∨ ".join(f"u.get {why_reg}#5 = {x}#32" for x in reasons)
        lines = "\n    ".join(f"({n_} : {ty})" for n_, ty in binders)
        return f'''section
open {opens} {ns}

/-- From where the entry reads the check's arguments: where they are intact
and the check answers yes, the machine comes to the end of `{self.function}`, with
the bytes that `memcpy` copied equal to those it copied from, or enters
the halt; where not, it halts. -/
theorem continues {params} (s : State) (h : Before {args} s)
    {lines} :
    Leads s fun u =>
      ({cond} →
        (u.pc = {self.end:#x}#32 ∧ WroteAll [{", ".join(f"{r_}#5" for r_ in every)}]
            [{", ".join(f"({a}, {n_})" for a, n_ in areas)}] s u ∧
          (∀ i, i < {n} → u.mem ({dst} + BitVec.ofNat 32 i) = s.mem ({src} + BitVec.ofNat 32 i)){still_said}) ∨
        (u.pc = {halt:#x}#32 ∧ ({halt_said}))) ∧
      (¬ ({cond}) → Halted u) := by
  refine Leads.then (resumes {args} s h) ?_
  rintro v ⟨hyes, hno⟩
  by_cases hc : {cond}
  · obtain ⟨hpc, hw{"".join(f", h{r_}" for r_, _ in said)}⟩ := hyes hc
    have e2 : v.get 2#5 = s.get 2#5 := hw.get (by decide){carried_text}
    refine Leads.then (onward v {" ".join(given)}) ?_
    rintro u (⟨{", ".join(names)}, hu, hcopy⟩ | ⟨hpc', hwhy⟩)
    · refine Leads.here ⟨fun _ => Or.inl ⟨by rw [hu]; rfl, ?_, ?_{still_holes}⟩, fun hn => absurd hc hn⟩
      · simp only [e2, {same_regs}{"".join(f"h{r_}, " for r_ in consts)}BitVec.reduceAdd] at hu
        rw [hu]
        exact WroteAll.then (ys := [{", ".join(f"{r_}#5" for r_ in regs)}]) {first_part} (by wrote_all) (by decide) (by decide)
      · intro i hi
        have := hcopy i hi
        {copied}{still_proofs}
    · exact Leads.here ⟨fun _ => Or.inr ⟨hpc', hwhy⟩, fun hn => absurd hc hn⟩
  · exact Leads.here ⟨fun hy => absurd hy hc, hno⟩

#print axioms continues

end
''', None

    def text(self, wrong=False):
        if not (self.copy and self.check and self.read):
            raise ValueError("the ways have no `memcpy`, no read or no check of the images")
        halt, why_reg, reasons = self.ending()[4:]
        n = self.copy[2]
        # The side conditions of calls and loops, from the windows of the
        # theorem at hand. Each way out sees only the facts it needs:
        # `bv_omega` with the whole context in view takes minutes for one
        # side condition. The arithmetic comes after `refine`: a `by` inside a
        # term that fails is logged, not a failure that `first` would see.
        sides, bounds = [], []
        for o in [self, *(r.part for r in self.rests.values())]:
            hyps, pairs = o.hyps()
            for b1, b2 in pairs:
                x = f"Apart.of_part (Apart.part apart{b1}_{b2} ?_ ?_) ?_"
                close = "<;> (clear * -; first | decide | bv_omega))"
                for line in (f"(refine {x} {close}", f"(refine Apart.symm ({x}) ?_ {close}"):
                    if line not in sides:
                        sides.append(line)
            fits = " ".join(n_ for n_, _ in hyps if n_.startswith(("fit", "room")))
            if f"(clear * - {fits}; bv_omega)" not in bounds:
                bounds.append(f"(clear * - {fits}; bv_omega)")
        beside = "".join(f"\n        | {x}" for x in sides + bounds)
        rests = "".join(r.part.theorem(r.name) + f"\n#print axioms {r.name}\n\n" for _, r in sorted(self.rests.items()))
        joined, self.unjoined = self.joined()
        imports = f"import MC.Find.{self.image}.Resumed.{'Consistent' if joined else 'Read'}"
        return f'''import MC.Proof.{self.image}Loops
{imports}
import MC.Find.Onward

/-!
# From where the entry goes on after `kernel.consistent` to the end of `{self.function}`

Written by `tools/onward.py`. From {self.start:#x}, where the theorem of
`tools/reads.py` leaves the entry, the machine comes to {self.end:#x}, where
the copy of `{self.function}` in the entry ends, with the {n} bytes that `memcpy`
copied there equal to those it copied from; or it enters the board's halt
(at {halt:#x}) with one of the reasons {", ".join(map(str, reasons))} in register {why_reg}.
What follows a loop after which every way ends is a theorem of its own.
{"`continues` joins `onward` with the reads' theorem `resumes`." if joined else "Not joined with the reads' theorem: " + self.unjoined + "."}
-/

set_option linter.unusedVariables false
set_option maxRecDepth 4000
set_option maxHeartbeats 32000000

open MC MC.Image.{self.image} MC.Proof

namespace MC.Find.{self.image}.Onward

set_option hygiene false in
/-- A side condition of a call or a loop, from the windows. -/
local macro "beside" : tactic =>
  `(tactic| first
      | (tidy; done)
      | (tidy; first
        | with_reducible assumption{beside}
        | apart_base))

{rests}{self.theorem("onward", wrong)}
#print axioms onward

{joined or ""}end MC.Find.{self.image}.Onward
'''

    @staticmethod
    def why(n, h):
        """That a register holds one of the reasons of a halt, from `h`, that
        it holds one of `n` of them."""
        if n == 1:
            return f"by simp only [{h}]; decide"
        return f"{h}.elim (fun h0 => by simp only [h0]; decide) (fun h1 => {Onward.why(n - 1, 'h1')})"

    @staticmethod
    def reason(k, n):
        return "rfl" if n == 1 else "Or.inr " * k + ("Or.inl rfl" if k < n - 1 else "rfl")


def main():
    image, program, read_image, function = sys.argv[1:5]
    module = f"MC/Find/{image}/Onward"
    print("| Theorem | From, to | Said by Lean | One byte more copied |\n|---|---|---|---|")
    try:
        o = Onward(image, program, read_image, function)
        text = o.text()
    except ValueError as why:
        print(f"| `{image}` | | {why} | |")
        sys.exit(1)
    yes = reads.accepted(module, text)
    wrong = reads.control(module, o.text(wrong=True)) if yes else ""
    print(f"| `onward` | {o.start:#x} to {o.end:#x} or the halt | {'proven' if yes else 'refused'} | {wrong} |")
    if o.unjoined:
        print(f"| `continues` | not written: {o.unjoined} | | |")
    else:
        print(f"| `continues` | from the reads to {o.end:#x} or the halt | {'proven' if yes else 'refused'} | {wrong} |")
    sys.exit(not yes or wrong == "ACCEPTED")


if __name__ == "__main__":
    main()
