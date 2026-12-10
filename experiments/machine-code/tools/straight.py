"""A run of calls in a function of the model, the first of which changes a
table that the later ones read.

`tools/chain.py` joins stretches that only read. Here the first stretch
stores: what it leaves in memory is the table of the model's result, and
the stretches behind it read that table. The calls are a part of a
function of the model, from one call to another; the tool writes that
part as a function of its own, shows that the model's function is what
comes before, this part, and what comes after, and proves of the part:
where it returns values, the machine gets from the first stretch to
behind the last one with them.

    straight.py <Image> <program> <function> <first call> <last call>

Nothing is searched: which stretch a call is comes from where the code
is, and where a result is from the stretch's own theorem. What is
assumed is the first stretch's condition, and that the words of the stack
that the code between stores to lie apart from the code.
"""
import os
import pathlib
import re
import subprocess
import sys

import chain
import enter
import outline
import trial

HERE = enter.HERE
REG = enter.REG
LIMIT = 24      # instructions between two stretches
JUMPS = ("j", "jal", "jalr", "jr", "ret", "mret", "ecall", "ebreak")


def registers(text):
    """The registers that a statement names."""
    return {int(n) for n in re.findall(r"\.get (\d+)#5", text)}


def at(text, state):
    """A statement about `s`, as one about the state `state`."""
    return re.sub(r"(?<![\w.«])s(?![\w»])", state, text)


class Stretch:
    """What `enter.py` proved of one loop, and how the loop's file says an
    entry of its table lies in memory."""

    def __init__(self, image, name):
        self.name = name
        file = (HERE / f"lean/MC/Find/{image}/Before/{name}.lean").read_text()
        m = re.search(r"^theorem called (.*) \(s : State\) \(h : Before (.*) s\) :\n    Gen\.Returns \((\S+) (.*)\) fun r =>", file, re.M)
        self.binders, self.before, self.function, self.given = enter.binders(m.group(1)), m.group(2).split(), m.group(3), chain.split(m.group(4))
        self.types = dict(re.findall(r"\((\S+) : ([^()]+|[^()]*\([^()]*\)[^()]*)\)", m.group(1)))
        m = re.search(r"^structure Before .*where\n((?:  .*\n)+)", file, re.M)
        self.fields = [(f.group(1), " ".join(f.group(2).split())) for f in re.finditer(r"^  (\w+) : ((?:.*)(?:\n    .*)*)", m.group(1), re.M)]
        self.start = int(dict(self.fields)["pc"].split("= ")[1].split("#")[0], 16)
        m = re.search(r"^def Behind \(s0 : State\) \(r : (.*)\) \(s : State\) : Prop := s\.pc = (0x[0-9a-f]+)#32 ∧ (Wrote(?:In)?) \[([^\]]*)\] (.*?)s0 s ∧ (.*)$", file, re.M)
        self.rtype, self.exit, self.stores = m.group(1), int(m.group(2), 16), m.group(3) == "WroteIn"
        self.wrote = {int(x.split("#")[0]) for x in m.group(4).split(", ") if x}
        self.area = chain.split(m.group(5).strip())
        self.said = re.sub(r"\b(Kept|Whole|Entry)\b", rf"{name}.\1", chain.bare(m.group(6)))
        self.spec = "theorem computes " in file
        loop = (HERE / f"lean/MC/Find/{image}/{name}.lean").read_text()
        m = re.search(r"^structure Entry \(s : State\) \(p : Word\) \(t : (\w+)\) : Prop where\n((?:  .*\n)+)", loop, re.M)
        self.element, self.entry = (m.group(1), re.findall(r"^  (\w+) : (.*)$", m.group(2), re.M)) if m else (None, [])
        m = re.search(r"rcases hst : t\.(\S+) with (.*?) <;>", loop)
        self.cases = (m.group(1), m.group(2)) if m else None
        m = re.search(r"^def Whole \(s : State\) \(r : .*\) : Prop :=\n  \(∀ h : 0 < r\.val\.length, Entry s \((.*)\) r\.val\[0\]\) ∧ "
                      r"∀ h : 1 < r\.val\.length, Entry s \((.*)\) r\.val\[1\]$", loop, re.M)
        self.whole = [m.group(1), m.group(2)] if m else None


def definition(function):
    """The arguments of a function of the model and the lines of its body."""
    whole = enter.MODEL.read_text()
    start = max(whole.find(f"\ndef {function}\n"), whole.find(f"\ndef {function} "))
    if start < 0:
        raise ValueError(f"`{function}` is not in the model")
    header, _, rest = whole[start:].partition(":= do\n")
    params = [(n, " ".join(t.split())) for group, t in re.findall(r"\(([^():]+) : ((?:[^()]|\([^()]*\))+)\)", header) for n in group.split()]
    return params, rest.split("\n\n")[0].rstrip("\n").split("\n")


class Run:
    """The calls of a part of a function, a stretch for each, and the
    code between the stretches."""

    def __init__(self, image, code, function, first, last):
        self.image, self.function = image, function
        self.name = function.split(".")[-1].capitalize()
        ops = {a: (op, args) for a, op, args in code}
        after = {a: b for (a, _, _), (b, _, _) in zip(code, code[1:])}
        every = []
        for p in sorted((HERE / f"lean/MC/Find/{image}/Before").glob("*.lean")):
            try:
                every.append(Stretch(image, p.stem))
            except (AttributeError, OSError):
                pass        # a stretch in a form that is not used here
        self.params, self.body = definition(function)
        begins = [k for k, line in enumerate(self.body) if re.search(rf"← {re.escape(first)}\b", line)]
        ends = [k for k, line in enumerate(self.body) if re.search(rf"← {re.escape(last)}\b", line)]
        if len(begins) != 1 or len(ends) != 1 or ends[0] <= begins[0]:
            raise ValueError("the two calls are not found once each, in this order")
        self.range = (begins[0], ends[0])
        # The calls: a function with a stretch, or one that only calls such a function.
        self.calls, self.unfold = [], {}
        for k, line in enumerate(self.body[begins[0]:ends[0] + 1]):
            m = re.fullmatch(r"\s*let (\w+) ← (\S+) (.*)", line)
            if not m:
                raise ValueError(f"a line of the model that is no call with one result: `{line.strip()}`")
            f, given = m.group(2), chain.split(m.group(3))
            if not any(s.function == f for s in every):
                params, body = definition(f)
                inner = re.fullmatch(r"\s*(\S+) (.*)", body[0]) if len(body) == 1 else None
                if not inner or not any(s.function == inner.group(1) for s in every):
                    raise ValueError(f"no stretch for `{f}`")
                self.unfold[k] = f
                names = {n: g for (n, _), g in zip(params, given)}
                f, given = inner.group(1), [chain.named(a, names) for a in chain.split(inner.group(2))]
            self.calls.append((m.group(1), f, given))
        # A stretch for each call: the one that straight code leads to.
        self.stretches, self.between = [], []
        for k, (_, f, _) in enumerate(self.calls):
            fits = [s for s in every if s.function == f]
            if k:
                found = []
                for s in fits:
                    a, way = self.stretches[-1].exit, []
                    while a != s.start and a in ops and len(way) < LIMIT and ops[a][0] not in outline.BRANCH and ops[a][0] not in JUMPS:
                        way.append(ops[a])
                        a = after.get(a)
                    if a == s.start:
                        found.append((s, way))
                if len(found) != 1:
                    raise ValueError(f"no stretch for `{f}` that straight code leads to from the one before")
                self.stretches.append(found[0][0])
                self.between.append(found[0][1])
            elif len(fits) != 1:
                raise ValueError(f"not one stretch for `{f}`")
            else:
                self.stretches.append(fits[0])
        first_ = self.stretches[0]
        if not first_.stores or not first_.whole or not first_.spec or any(s.stores for s in self.stretches[1:]):
            raise ValueError("not a first stretch that stores a table of two entries, and others that only read")
        # What the code between stores and writes.
        self.words, self.moved = [], []
        for way in self.between:
            words, moved = [], set()
            for op, args in way:
                if op in outline.STORE:
                    m = re.fullmatch(r"(\w+),\s*(-?\w+)\(sp\)", args.split("#")[0].strip())
                    if op not in ("sw", "swsp") or not m:
                        raise ValueError(f"a store between two stretches that is not a word of the stack: `{op} {args}`")
                    words.append(int(m.group(2), 0))
                else:
                    rd = outline.written(op, args)
                    if rd is None or rd in ("sp", "zero"):
                        raise ValueError(f"an instruction between two stretches that is not followed: `{op} {args}`")
                    moved.add(REG.index(rd))
            if len(words) > 1:
                raise ValueError("more than one store between two stretches")
            self.words.append(words)
            self.moved.append(moved)
        self.later = sorted({w for words in self.words for w in words})
        self.written = set().union(*(s.wrote for s in self.stretches), *self.moved)
        if 2 in self.written:
            raise ValueError("the stack pointer is written")
        # A result stays where its stretch leaves it.
        for k, s in enumerate(self.stretches[1:], 1):
            for j in range(k + 1, len(self.stretches)):
                if registers(s.said) & (self.stretches[j].wrote | self.moved[j - 1]):
                    raise ValueError(f"the result of `{s.function}` is not kept to the end")
        names = lambda s, given: {b: g for b, g in zip(s.given, given)}
        self.names = [names(s, given) for s, (_, _, given) in zip(self.stretches, self.calls)]
        used = [g for _, _, given in self.calls for g in given]
        bound = [v for v, _, _ in self.calls]
        self.free = [g for g in dict.fromkeys(used) if g not in bound and re.fullmatch(r"«?\w+»?", g) and g != "none"]
        self.kinds = {}
        for s, name in zip(self.stretches, self.names):
            for b, g in name.items():
                self.kinds.setdefault(g, s.types.get(b))
        self.keep = sorted((registers(" ".join(t for s in self.stretches for _, t in s.fields) + " ".join(first_.whole)) | {2}) - self.written)

    def text(self, wrong=False):
        image, st, calls = self.image, self.stretches, self.calls
        first, last = st[0], st[-1]
        nl = "\n"
        regs = lambda rs: "[" + ", ".join(f"{x}#5" for x in sorted(rs)) + "]"
        word = lambda state, off: f"{state}.get 2#5 + {off}#32"
        later = lambda state: "[" + ", ".join(f"({word(state, off)}, 4)" for off in self.later) + "]"
        params = " ".join(f"({v} : {self.kinds[v]})" for v in self.free)
        free = " ".join(self.free)
        results = [v for v, _, _ in calls]
        rtype = " × ".join(f"({s.rtype})" for s in st)
        proj = lambda k: "r" if len(st) == 1 else "r." + "2." * k + ("1" if k < len(st) - 1 else "")
        proj = lambda k, n=len(st): "r" if n == 1 else ("r." + ".".join(["2"] * k + ["1"]) if k < n - 1 else "r." + ".".join(["2"] * k))
        said = [chain.named(s.said, {"r": proj(k)}) for k, s in enumerate(st)]
        if wrong:
            # A result where it is not: two registers of the last one exchanged.
            found = list(dict.fromkeys(re.findall(r"s\.get (\d+)#5", said[-1])))
            if len(found) < 2:
                raise ValueError("no two registers to exchange")
            a, b = found[:2]
            said[-1] = re.sub(r"s\.get (\d+)#5", lambda g: f"s.get {b if g.group(1) == a else a if g.group(1) == b else g.group(1)}#5", said[-1])
        whole = regs(self.written)
        areas0 = f"[({first.area[0]}, {first.area[1]})" + "".join(f", ({word('s0', off)}, 4)" for off in self.later) + "]"
        args = lambda k, state: " ".join(chain.named(b, self.names[k]) for b in st[k].before) + f" {state}"
        called = lambda k, state: " ".join(chain.named(b, self.names[k]) for b in st[k].binders) + f" {state}"
        short = self.function.split(".")[-1]
        pad = min(len(line) - len(line.lstrip()) for line in self.body)
        body = [line[pad:] for line in self.body]
        b0, b1 = self.range
        indent = " " * (len(body[b0]) - len(body[b0].lstrip()))
        joined = body[:b0] + [f"{indent}let ({', '.join(results)}) ← part {free}"] + body[b1 + 1:]
        out = [f"import MC.Find.{image}.Before.{s.name}" for s in st] + ["import MC.Find.Chain", "import DeRTOS.Proofs.Kernel", "", f"""/-!
# From {first.start:#x} to {last.exit:#x}, against a part of `{self.function}`

Written by `tools/straight.py`. The calls of `{self.function}` from
`{calls[0][1]}` to `{calls[-1][1]}` are the stretches {', '.join(f'`{s.name}`' for s in st)} and the code
between them. The first one changes the table; what it leaves in memory
is the table that the model's function returns, with every field of an
entry, and that is what the later ones read.
-/

open MC MC.Image.{image}
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.{image}.Chain{self.name}

/-- The calls from `{calls[0][1]}` to `{calls[-1][1]}`, as the model has them. -/
def part {params} : Result ({rtype}) := do
{nl.join('  ' + line.strip() for line in self.body[b0:b1 + 1])}
  ok ({', '.join(results)})

/-- The model's function is what comes before these calls, the calls,
and what comes after them. -/
theorem {short}_eq {' '.join(f'({n} : {t})' for n, t in self.params)} :
    {self.function} {' '.join(n for n, _ in self.params)} = (do
{nl.join('      ' + line for line in joined)}) := by
  unfold {self.function} part
  first | rfl | (simp only [bind_assoc_eq, bind_ok, bind_tc_ok]; done) | (simp only [bind_assoc_eq, bind_ok, bind_tc_ok]; rfl) | (simp; done) | (simp; rfl)

/-- At {first.start:#x}: what the first stretch asks for, and that the code
lies apart from what the code between the stretches stores. -/
structure Before {params} (s : State) : Prop where
  first : {first.name}.Before {args(0, 's')}
{nl.join(f"  clear{off} : Apart entry code.size ({word('s', off)}) 4" for off in self.later)}

/-- Behind the last stretch: every result where its stretch leaves it,
and of the state `s0` at {first.start:#x} the memory outside the table
{'and the words stored between ' if self.later else ''}and every register that nothing on the way writes. -/
def Behind (s0 : State) (r : {rtype}) (s : State) : Prop :=
  s.pc = {last.exit:#x}#32 ∧ WroteAll {whole} {areas0} s0 s ∧
  {(' ∧' + nl + '  ').join(said)}
"""]
        # An entry as the first stretch says it is an entry as a later one reads it.
        told = next(n for n, (_, t) in enumerate(first.entry) if "Told" in t)
        hs = ", ".join(f"h{n}" for n in range(len(first.entry)))
        for s in st[1:]:
            if s.entry:
                out.append(f"""theorem to_{s.name.lower()} {{s : State}} {{p : Word}} {{t : {first.element}}} (h : {first.name}.Entry s p t) : {s.name}.Entry s p t := by
  obtain ⟨{hs}⟩ := h
  refine ⟨{', '.join('?_' for _ in s.entry)}⟩ <;> first
    | assumption
    | (rcases hst : t.{first.cases[0]} with {first.cases[1]} <;> simp only [hst, {first.name}.Told, {s.name}.Told] at h{told} ⊢ <;> exact h{told})
""")
        states = ["u0"]
        hgs = lambda: ", ".join(f"hg_{x}_{g}" for x in states for g in self.keep)
        place = lambda: f"(first | rfl | ((try simp only [↓reduceIte, Nat.succ_ne_zero, {hgs()}]); first | done | bv_omega))"
        scalar = lambda: f"first | rfl | assumption | omega | ((try simp only [{hgs()}]); first | assumption | bv_omega | omega)"
        outside = "(fun _ hp => (List.not_mem_nil hp).elim)" if not self.later else "(by outside_all)"
        table = calls[0][2][st[0].given.index(next(b for b in st[0].given if (st[0].types.get(b) or "").startswith("Slice")))] if True else None
        out.append(f"""set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
/-- Where the calls return values, the machine gets from {first.start:#x}
to {last.exit:#x} with them. -/
theorem chain {params} (s : State) (h : Before {free} s) :
    Gen.Returns (part {free}) fun r => Leads s (Behind s r) := by
  unfold part""")
        for f, t in first.fields:
            if f not in ("loaded", "pc") and not re.search(r"Entry|Apart|Loaded", t):
                out.append(f"  first | have hf_{f} := h.first.{f} rfl | have hf_{f} := h.first.{f}")
        for off in self.later:
            out.append(f"  have hclear{off} := h.clear{off}")
        v0 = results[0]
        out.append(f"""  refine Gen.Returns.bind (returns_of_spec ({first.name}.computes {called(0, 's')} h.first)) fun {v0} h0 => ?_
  obtain ⟨hspec0, hl0⟩ := h0
  have hlen0 : {v0}.val.length = {table}.val.length := by simp [hspec0]
  refine returns_after hl0 fun u0 hq0 => ?_
  obtain ⟨hpc_u0, hw0, hall0⟩ := hq0""")
        for g in self.keep:
            out.append(f"  have hg_u0_{g} : u0.get {g}#5 = s.get {g}#5 := hw0.get (by decide)")
        out.append("  have hload_u0 : Loaded u0.mem entry code := h.first.loaded.wrote_in hw0 h.first.clear")
        for i, p in enumerate(first.whole):
            out.append(f"  have he{i}_u0 : {first.name}.Entry u0 ({at(p, 'u0')}) ({v0}.val[{i}]'(by omega)) := hall0.{i + 1} (by omega)")
        out.append(f"  have hs_u0 : WroteAll [] {later('s')} u0 u0 := WroteAll.none _ _ _")
        since = set()

        def moved(new, old, fact, wrote, pending):
            """What is known of the state `old`, for the state `new` that
            `fact` leads to."""
            nonlocal since
            since |= wrote
            states.append(new)
            for g in self.keep:
                out.append(f"  have hg_{new}_{g} : {new}.get {g}#5 = s.get {g}#5 := ({fact}.get (by decide)).trans hg_{old}_{g}")
            for i, p in enumerate(first.whole):
                out.append(f"  have he{i}_{new} : {first.name}.Entry {new} ({at(p, 'u0')}) ({v0}.val[{i}]'(by omega)) :=\n"
                           f"    he{i}_u0.near fun d hd => hs_{new}.word _ {outside}")
            for j in pending:
                kept = at(chain.named(st[j].said, {"r": results[j]}), new)
                rw = ", ".join(f"{fact}.get (by decide)" for _ in registers(kept))
                out.append(f"  have hk{j}_{new} : {kept} := by\n    {'rw [' + rw + ']' if rw else 'skip'}\n    exact hk{j}_{old}")

        cur = "u0"
        for k in range(1, len(st)):
            s = st[k]
            if self.between[k - 1]:
                w, puts = f"w{k}", ""
                for off in self.words[k - 1]:
                    puts += f" | refine WroteAll.put ?_ _ _ (a := {word('s', off)}) (n := 4) (by simp) ?_"
                out.append(f"""  have link{k} : Leads {cur} fun w => w.pc = {s.start:#x}#32 ∧ Loaded w.mem entry code ∧
      WroteAll {regs(self.moved[k - 1])} {later('s')} {cur} w := by
    walk_to {s.start:#x}#32
    subst_vars
    refine Leads.here ⟨by tidy, by is_loaded, ?_⟩
    (repeat (with_reducible first | refine WroteAll.jump ?_ _ | refine WroteAll.set ?_ (by decide) _{puts}))
    all_goals first | exact WroteAll.none _ _ _ | (tidy; bv_omega) | ((try simp only [{hgs()}]); bv_omega)
  refine returns_after link{k} fun {w} hl{k} => ?_
  obtain ⟨hpc_{w}, hload_{w}, hcw{k}⟩ := hl{k}
  have hs_{w} : WroteAll {regs(since | self.moved[k - 1])} {later('s')} u0 {w} :=
    WroteAll.then (zs := {regs(since | self.moved[k - 1])}) hs_{cur} hcw{k} (by decide) (by decide)""")
                moved(w, cur, f"hcw{k}", self.moved[k - 1], range(1, k))
                cur = w
            holes = [(f, at(chain.named(t, self.names[k]), cur)) for f, t in s.fields if f not in ("loaded", "pc")]
            out.append(f"  have hb{k} : {s.name}.Before {args(k, cur)} := by\n"
                       f"    refine ⟨hload_{cur}, hpc_{cur}{''.join(', ?_' for _ in holes)}⟩")
            for f, t in holes:
                if "Entry" in t:
                    one = " | ".join(f"(refine (to_{s.name.lower()} he{i}_{cur}).of_word (fun _ => rfl) rfl ?_ rfl; {place()})" for i in range(len(first.whole)))
                    out.append(f"    · first\n      | (intro j hj\n         rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> first | {one})\n"
                               f"      | (intro _\n         first | {one})")
                else:
                    out.append(f"    · {scalar()}")
            if k in self.unfold:
                out.append(f"  unfold {self.unfold[k]}")
            u = f"u{k}"
            out.append(f"""  refine returns_then ({s.name}.called {called(k, cur)} hb{k}) fun {results[k]} {u} hq{k} => ?_
  obtain ⟨hpc_{u}, hw{k}, hk{k}_{u}⟩ := hq{k}
  have hload_{u} : Loaded {u}.mem entry code := hw{k}.1 ▸ hload_{cur}
  have hs_{u} : WroteAll {regs(since | s.wrote)} {later('s')} u0 {u} :=
    WroteAll.then (zs := {regs(since | s.wrote)}) hs_{cur} (hw{k}.all _) (by decide) (by decide)""")
            moved(u, cur, f"hw{k}", s.wrote, range(1, k))
            cur = u
        out.append(f"  refine Gen.Returns.ok_iff.mpr (Leads.here ⟨hpc_{cur}, ?_, ⟨{', '.join('fun _ => ?_' for _ in first.whole)}⟩"
                   f"{''.join(f', hk{j}_{cur}' for j in range(1, len(st)))}⟩)")
        out.append(f"  · exact WroteAll.then (zs := {whole}) (hw0.all (by simp)) (hs_{cur}.more (by simp)) (by decide) (by decide)")
        for i, p in enumerate(first.whole):
            out.append(f"  · refine he{i}_{cur}.at ?_ rfl\n    {place()}")
        out.append(f"\n#print axioms chain\n#print axioms {short}_eq\n\nend MC.Find.{image}.Chain{self.name}\n")
        return "\n".join(out)


def main():
    image, program, function, first, last = sys.argv[1:6]
    _, code = outline.function(program, enter.SYMBOL)
    try:
        run = Run(image, code, function, first, last)
        lean = run.text()
    except ValueError as why:
        print(f"| `{function}` | | | {why} | |")
        sys.exit(1)
    module = f"MC/Find/{image}/Chain/{run.name}"
    enter.checked("MC/Find/Chain")
    for s in run.stretches:
        enter.checked(f"MC/Find/{image}/Before/{s.name}")

    def said(text):
        t = trial.Trial(module, text)
        try:
            done = subprocess.run([HERE / "check.sh", module], capture_output=True, text=True, timeout=1800,
                                  env={**os.environ, "MC_OVER": t.over.name})
        except subprocess.TimeoutExpired:
            return None
        out = done.stdout + done.stderr
        if os.environ.get("CHAIN_LOG"):
            pathlib.Path(os.environ["CHAIN_LOG"]).write_text(text + "\n-----\n" + out)
        return done.returncode == 0 and "error" not in out and "sorry" not in out

    yes = said(lean)
    control = said(run.text(wrong=True)) if yes else None
    if yes:
        file = HERE / f"lean/{module}.lean"
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(lean)
    word = lambda v: "proven" if v else "refused" if v is False else "not ended"
    print("| Function | Calls | Stretches | From, to | Said by Lean | The wrong statement |\n|---|---|---|---|---|---|")
    print(f"| `{function}` | `{first}` to `{last}` | {' → '.join(s.name for s in run.stretches)} | {run.stretches[0].start:#x} to {run.stretches[-1].exit:#x} | "
          f"{word(yes)} | {'' if not yes else 'ACCEPTED' if control else word(control)} |")
    sys.exit(0 if yes and control is False else 1)


if __name__ == "__main__":
    main()
