"""From the reads of the check's arguments to where the guard of the
entry's `match` has decided: the theorems of `tools/onward.py` and
`tools/guard.py`, joined.

    decided.py <Image>

`continues` (in `lean/MC/Find/<Image>/Onward.lean`) leaves the machine at
the end of `check`, with some registers and some areas written, and the
registers it names holding what the reads loaded; `guard` (in
`Guard.lean`) begins there. The tool reads both statements and writes the
theorem from the first read on: where the values are intact and the state
is consistent, the machine enters the halt, or comes where the guard says
for each case of the task that ran; where not, it halts.

What `guard` assumes is assumed of the start, with the registers put in
that the code before leaves alone or names the value of. It is carried
across the code before: the words it reads lie apart from the areas that
code wrote, and the tables it reads lie apart from that code's windows
(assumed, one fact for each table and window).

Lean is the judge: the file is kept if it is accepted, and the same
statement with the places of the two answers swapped must be refused.
"""
import re
import sys

import reads

HERE = reads.HERE
WORD = 2**32


def groups(block):
    """The top-level `(name : type)` binders of a block, in order."""
    out, depth, start = [], 0, None
    for i, ch in enumerate(block):
        if ch == "(":
            if depth == 0:
                start = i
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0:
                name, ty = block[start + 1:i].split(" : ", 1)
                out.append((name.strip(), " ".join(ty.split())))
    return out


def items(block):
    """The `(place, size)` items of a list."""
    return [(" ".join(a.split()), int(n)) for a, n in
            (re.fullmatch(r"(.*), (\d+)", body).groups() for body in
             (block[s + 1:e] for s, e in spans(block)))]


def spans(block):
    out, depth, start = [], 0, None
    for i, ch in enumerate(block):
        if ch == "(":
            if depth == 0:
                start = i
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0:
                out.append((start, i))
    return out


def listed(xs):
    return "[" + ", ".join(f"({a}, {n})" for a, n in xs) + "]"


class Decided:
    def __init__(self, image):
        self.image = image
        base = HERE / f"lean/MC/Find/{image}"
        onward = (base / "Onward.lean").read_text()
        m = re.search(r"theorem continues (.*?) \(s : State\) \(h : Before (.*?) s\)\n(.*?) :\n"
                      r"    Leads s fun u =>\n      \((.*?) →\n"
                      r"        \(u\.pc = (0x[0-9a-f]+)#32 ∧ WroteAll \[(.*?)\]\n\s*\[(.*?)\] s u ∧\n(.*?)\) ∨\n"
                      r"        \((u\.pc = 0x[0-9a-f]+#32 ∧ .*?)\)\) ∧\n", onward, re.S)
        if not m:
            raise ValueError("`continues` is not of the form the tool knows")
        params, self.args, binders, self.cond, end, regs, areas, rest, self.halt = m.groups()
        self.params = groups(params)
        self.binders = groups(binders)
        self.end = int(end, 16)
        self.regs = [int(x) for x in re.findall(r"(\d+)#5", regs)]
        self.areas = items(areas)
        self.held = {int(r_): v for r_, v in
                     re.findall(r"u\.get (\d+)#5 = (\d+#32|s\.word \([^()]*\))", rest)}
        self.opens = re.search(r"^section\nopen (.*)$", onward, re.M).group(1)

        guard = (base / "Guard.lean").read_text()
        m = re.search(r"theorem guard (.*?) \(current : Option Std\.Usize\) \(s : State\)\n"
                      r"    \(hcur : OrNone (\d+)#32 \(s\.get (\d+)#5\) current\)\n(.*?) :\n"
                      r"    match current with\n    \| none => Leads s fun u => (.*?)\n"
                      r"    \| some (\w+) => (.*?) ⦃ r => \((.*?)\) ∧ Leads s fun u => (.*?) ⦄ := by", guard, re.S)
        if not m:
            raise ValueError("`guard` is not of the form the tool knows")
        gparams, _, tid_reg, gbinders, idle_post, self.tid, _, said, post = m.groups()
        self.gparams = groups(gparams)
        self.gbinders = groups(gbinders)
        if self.end != int(re.search(r"\(hpc : s\.pc = (0x[0-9a-f]+)#32\)", gbinders).group(1), 16):
            raise ValueError("`guard` does not begin where `continues` ends")
        self.tid_reg = int(tid_reg)
        if not self.held.get(self.tid_reg, "").startswith("s.word"):
            raise ValueError("the code before does not say what the register of the task holds")
        if not said.startswith("r = true ↔ "):
            raise ValueError("the specification does not say what the result means")
        self.holds = said[len("r = true ↔ "):]
        m = re.fullmatch(r"Reached (0x[0-9a-f]+)#32 \[(.*?)\] \[(.*)\] s u", " ".join(idle_post.split()))
        self.idle = (int(m.group(1), 16), [int(x) for x in re.findall(r"(\d+)#5", m.group(2))], items(m.group(3)))
        m = re.fullmatch(r"Reached \(if r then (0x[0-9a-f]+)#32 else (0x[0-9a-f]+)#32\) \[(.*?)\] \[(.*)\] s u",
                         " ".join(post.split()))
        self.some = (int(m.group(1), 16), int(m.group(2), 16),
                     [int(x) for x in re.findall(r"(\d+)#5", m.group(3))], items(m.group(4)))

        # Names of the guard's that the theorem before uses already.
        taken = {n for n, _ in self.params + self.binders} | {"h", "s", "u", "v", "current"}
        self.renamed = {n: n + "'" for n, _ in self.gparams + self.gbinders if n in taken}
        # The windows of the code before: where it wrote, apart from the code.
        self.windows = [(n, re.fullmatch(r"Apart entry code\.size (.*)", ty).group(1)) for n, ty in self.binders
                        if re.fullmatch(r"code\w+", n) and ty.startswith("Apart entry ")]
        for r_ in {int(x) for _, ty in self.gbinders for x in re.findall(r"s\.get (\d+)#5", ty)}:
            if r_ in self.regs and r_ not in self.held:
                raise ValueError(f"the code before writes register {r_}, which the guard's assumptions name")

    def name(self, n):
        return self.renamed.get(n, n)

    def of_start(self, text):
        """A term of where the guard begins, said of the start."""
        def one(m):
            r_, c = int(m.group(1)), int(m.group(2) or 0)
            v = self.held.get(r_) if r_ in self.regs else None
            if v is None:
                return m.group(0)
            if re.fullmatch(r"\d+#32", v):
                return f"{(int(v[:-3]) + c) % WORD:#x}#32"
            return f"({v})" + (f" + {c}#32" if c else "")
        text = re.sub(r"s\.get (\d+)#5(?: \+ (\d+)#32)?", one, text)
        for old, new in self.renamed.items():
            text = re.sub(rf"(?<![\w.']){re.escape(old)}(?![\w'])", new, text)
        return text

    def tables(self):
        """The tables that the guard reads, as its facts name them: a
        pointer read from the stack, and a size."""
        out = {}
        for n, ty in self.gbinders:
            m = re.fullmatch(r"Apart \((s\.word .*?)\) \((\d+) \* (\w+)\.val\.length\) .*", ty)
            if m:
                out.setdefault(n.split("_")[0], (m.group(1), m.group(2), m.group(3)))
        return out

    def statement(self, wrong=False):
        true, false, regs_some, areas_some = self.some
        if wrong:
            true, false = false, true
        idle_at, regs_idle, areas_idle = self.idle
        params = " ".join(f"({n} : {ty})" for n, ty in self.params)
        gparams = " ".join(f"({self.name(n)} : {ty})" for n, ty in self.gparams)
        lines = [f"({n} : {ty})" for n, ty in self.binders]
        same = {ty: n for n, ty in self.binders}
        self.given = []
        for n, ty in self.gbinders:
            if n in ("hload", "hpc") or ty.startswith("Loaded "):
                self.given.append((n, ty, None))
                continue
            said = self.of_start(ty)
            if n.startswith(("fit", "room")) and "s." not in said:
                self.given.append((n, ty, "decide"))
                continue
            if said in same:
                self.given.append((n, ty, same[said]))
                continue
            lines.append(f"({self.name(n)} : {said})")
            self.given.append((n, ty, self.name(n)))
        self.carry = []
        for t, (ptr, size, length) in self.tables().items():
            for w, win in self.windows:
                fact = f"{t}_{w.replace('code', 'c')}"
                self.carry.append((fact, t, w))
                lines.append(f"({fact} : Apart ({self.of_start(ptr)}) ({size} * {self.name(length)}.val.length) {win})")
        binders = "\n    ".join(lines)
        reg = lambda rs: "[" + ", ".join(f"{x}#5" for x in sorted(set(rs))) + "]"
        before = listed(self.areas)
        idle = listed([(self.of_start(a), n) for a, n in areas_idle])
        some = listed([(self.of_start(a), n) for a, n in areas_some])
        holds = self.of_start(self.holds)
        return f'''theorem decided {params} {gparams} (s : State) (h : Before {self.args} s)
    {binders} :
    Leads s fun u =>
      ({self.cond} →
        ({self.halt}) ∨
        (match current with
         | none => Reached {idle_at:#x}#32 {reg(self.regs + regs_idle)} ({before} ++ {idle}) s u
         | some {self.tid} =>
           ({holds} → Reached {true:#x}#32 {reg(self.regs + regs_some)} ({before} ++ {some}) s u) ∧
           (¬ ({holds}) → Reached {false:#x}#32 {reg(self.regs + regs_some)} ({before} ++ {some}) s u))) ∧
      (¬ ({self.cond}) → Halted u)'''

    def text(self, wrong=False):
        stated = self.statement(wrong)
        fits = " ".join(n for n, _ in self.binders if n.startswith(("fit", "room")))
        fits += " " + " ".join(mine for n, _, mine in self.given if n.startswith(("fit", "room")) and mine != "decide")
        aparts = [n for n, ty in self.binders if n.startswith("apart")]
        rows = [f"r_{t}_{w}" for _, t, w in self.carry]
        outs = [f"(clear * - {fits}; bv_omega)"]
        for x in rows + aparts + [f"(Apart.symm {a} (by decide))" for a in aparts]:
            outs.append(f"(refine Apart.word_out {x} ?_ ?_ <;> (clear * - {fits}; bv_omega))")
        carried = "".join(f"\n      | {o}" for o in outs)
        holes = ", ".join("?_" for _ in self.areas)
        held = sorted(r_ for r_ in self.held)
        kept = sorted({2} | {int(x) for _, ty in self.gbinders for x in re.findall(r"s\.get (\d+)#5", ty)}
                      - set(self.regs))
        same = [f"e{r_}" for r_ in kept] + [f"h{r_}" for r_ in held] + ["BitVec.reduceAdd"]
        same_text = ", ".join(same)
        # What the guard assumes, at the end of the code before.
        loaded = {n: ty for n, ty in self.binders if ty.startswith("Loaded ")}
        args = []
        for n, ty, mine in self.given:
            if n == "hpc":
                args.append("hpc")
            elif mine == "decide":
                args.append(f"(by simp only [{same_text}]; decide)")
            elif ty.startswith("Loaded "):
                image = re.match(r"Loaded s\.mem (?:Image\.(\w+)\.)?entry", ty).group(1)
                if image is None:
                    src = "h.loaded"
                elif ty in loaded.values():
                    src = next(k for k, t in loaded.items() if t == ty)
                else:
                    src = "h.read"
                code = "Apart entry code.size" if image is None else f"Apart Image.{image}.entry Image.{image}.code.size"
                facts = [k for k, t in self.binders if t.startswith(code + " ")]
                alts = " | ".join(f"(refine Apart.of_part {f} ?_; clear * - {fits}; bv_omega)" for f in facts)
                args.append(f"(MC.Loaded.wrote_all {src} hw (by\n        "
                            "simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]\n        "
                            f"repeat' apply And.intro\n        all_goals first | {alts}))")
            else:
                row = ""
                if ty.startswith("∀ j"):
                    tables = [t for t, (ptr, _, _) in self.tables().items() if ptr in ty]
                    row = "intro j hj\n        " + "".join(
                        f"have r_{t}_{w} := MC.Find.Apart.row {f} hj\n        " for f, t, w in self.carry if t in tables)
                ends = " j hj" if row else ""
                args.append(f"(by\n        {row}first\n          | exact {mine}{ends}\n"
                            f"          | (simp only [{same_text}]; first | exact {mine}{ends} | "
                            f"(simp (disch := carried) only [hw.word]; exact {mine}{ends})))")
        given = "\n        ".join(a.replace("\n", "\n  ") for a in args)
        gargs = " ".join(self.name(n) for n, _ in self.gparams)
        names = " ".join(n for n, _ in self.binders)
        rs = "".join(f", h{r_}" for r_ in sorted(self.held))
        eqs = "".join(f"\n      have e{r_} : v.get {r_}#5 = s.get {r_}#5 := hw.get (by decide)" for r_ in sorted({2, *kept}))
        r_ = self.tid_reg
        frame = ("unfold Reached at hu ⊢\n"
                 f"        simp only [{same_text}] at hu\n"
                 "        exact ⟨hu.1, WroteAll.then (hw.more (List.subset_append_left _ _)) "
                 "(hu.2.more (List.subset_append_right _ _)) (by decide) (by decide)⟩")
        ns = f"MC.Find.{self.image}"
        return f'''import MC.Find.{self.image}.Onward
import MC.Find.{self.image}.Guard

/-!
# From the reads of the check's arguments to where the guard has decided

Written by `tools/decided.py`: `continues` of `tools/onward.py`, then
`guard` of `tools/guard.py` where it begins. What the guard assumes is
assumed of the start, with the registers put in that the code before
leaves alone or names the value of, and carried across that code: the
words it reads lie apart from the areas written, the tables apart from
the windows (one assumption for each table and window).
-/

set_option linter.unusedVariables false
set_option maxRecDepth 8000
set_option maxHeartbeats 6400000

open MC MC.Find MC.Image.{self.image} MC.Proof
open {self.opens} {ns}.Onward

namespace {ns}.Decided

set_option hygiene false in
/-- A word that the guard reads, which the code before did not write. -/
local macro "carried" : tactic => `(tactic| first
  | (simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
     refine ⟨{holes}⟩
     all_goals first{carried})
  | fail)

/-- From the first read: where the values are intact and the state is
consistent, the machine enters the halt, or comes where the guard says
for each case of the task that ran; where not, it halts. -/
{stated} := by
  refine Leads.then (continues {self.args} s h {names}) ?_
  rintro v ⟨hyes, hno⟩
  by_cases hc : {self.cond}
  · rcases hyes hc with ⟨hpc, hw, -{rs}⟩ | ⟨hpc, hwhy⟩
    · {eqs.strip()}
      have hg := {ns}.Guard.guard {gargs} current v (by rw [h{r_}]; exact h.current)
        {given}
      cases current with
      | none =>
        try dsimp only at hg
        refine Leads.then hg fun u hu => Leads.here ⟨fun _ => Or.inr ?_, fun hn => absurd hc hn⟩
        dsimp only
        {frame}
      | some {self.tid} =>
        try dsimp only at hg
        obtain ⟨r, _, hr1, hr2⟩ := MC.Find.returned hg
        refine Leads.then hr2 fun u hu => Leads.here ⟨fun _ => Or.inr ?_, fun hn => absurd hc hn⟩
        dsimp only
        cases r
        · simp only [Bool.false_eq_true, ↓reduceIte] at hu
          refine ⟨fun hp => absurd (hr1.mpr hp) (by decide), fun _ => ?_⟩
          {frame.replace(chr(10) + "        ", chr(10) + "          ")}
        · simp only [↓reduceIte] at hu
          refine ⟨fun _ => ?_, fun hn => absurd (hr1.mp rfl) hn⟩
          {frame.replace(chr(10) + "        ", chr(10) + "          ")}
    · exact Leads.here ⟨fun _ => Or.inl ⟨hpc, hwhy⟩, fun hn => absurd hc hn⟩
  · exact Leads.here ⟨fun hy => absurd hy hc, hno⟩

#print axioms decided

end {ns}.Decided
'''


def main():
    image = sys.argv[1]
    module = f"MC/Find/{image}/Decided"
    print("| Theorem | From, to | Said by Lean | The places of the two answers swapped |\n|---|---|---|---|")
    try:
        d = Decided(image)
        text = d.text()
    except ValueError as why:
        print(f"| `{image}` | | {why} | |")
        sys.exit(1)
    if not reads.accepted(module, text):
        print(f"| `decided` | from the reads | refused | |")
        sys.exit(1)
    wrong = reads.control(module, d.text(wrong=True))
    print(f"| `decided` | from the reads to {d.idle[0]:#x}, {d.some[0]:#x} (holds), {d.some[1]:#x} (not), "
          f"or the halt | proven | {wrong} |")
    sys.exit(wrong == "ACCEPTED")


if __name__ == "__main__":
    main()
