"""A function that the compiler left as a function, and the places that
call it.

`tools/enter.py`, run for the function, proves its stretch: from its
first instruction to behind its loop, against the function of the model.
This tool adds the return (the straight code from there to `jr ra`) and
then writes, for every place in the kernel's entry that calls it, a file
in the form of a stretch: from the instructions that set the arguments
to the instruction behind the call. What such a stretch asks for is what
the function asks for, said of the state before the arguments are set.
So a call is a stretch like any other for the tools that join stretches.

    call.py <Image> <program> <Image of the function> <symbol> <Stretch>

`<Stretch>` is the name of the function's stretch in its own image.
"""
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
OPEN = "open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config"


def regs(rs):
    return "[" + ", ".join(f"{x}#5" for x in sorted(rs)) + "]"


class Function:
    """The stretch of the function, as its file states it."""

    def __init__(self, image, name):
        self.image, self.name = image, name
        file = (HERE / f"lean/MC/Find/{image}/Before/{name}.lean").read_text()
        m = re.search(r"^theorem called (.*) \(s : State\) \(h : Before (.*) s\) :\n    Gen\.Returns \((\S+) (.*)\) fun r =>", file, re.M)
        self.binders, self.before, self.function, self.given = m.group(1), m.group(2), m.group(3), m.group(4)
        m = re.search(r"^structure Before .*where\n((?:  .*\n)+)", file, re.M)
        self.fields = [(f.group(1), " ".join(f.group(2).split())) for f in re.finditer(r"^  (\w+) : ((?:.*)(?:\n    .*)*)", m.group(1), re.M)]
        self.start = int(dict(self.fields)["pc"].split("= ")[1].split("#")[0], 16)
        self.fields = [(f, t) for f, t in self.fields if f not in ("loaded", "pc")]
        m = re.search(r"^def Behind \(s0 : State\) \(r : (.*)\) \(s : State\) : Prop := s\.pc = (0x[0-9a-f]+)#32 ∧ Wrote \[([^\]]*)\] s0 s ∧ (.*)$", file, re.M)
        self.rtype, self.exit, self.said = m.group(1), int(m.group(2), 16), m.group(4)
        self.wrote = {int(x.split("#")[0]) for x in m.group(3).split(", ") if x}
        self.home = f"MC.Find.{image}.{name}"

    def back(self, code):
        """The file with the return: the straight code behind the loop
        moves the result to where the caller looks for it."""
        ops = {a: (op, args) for a, op, args in code}
        after = {a: b for (a, _, _), (b, _, _) in zip(code, code[1:])}
        a, values, moved = self.exit, enter.Values(), set()
        while ops[a] != ("jr", "ra"):
            op, args = ops[a]
            if not values.step(op, args):
                raise ValueError(f"behind the loop the function does not return straight: `{op} {args}`")
            moved.add(REG.index(outline.written(op, args)))
            a = after[a]
        if 1 in self.wrote | moved:
            raise ValueError("the function writes the return address")
        # A register of the result that was moved is where it was moved to.
        to = {}
        for reg in moved:
            base, c = values.get(REG[reg])
            g = re.fullmatch(r"s\.get (\d+)#5", base or "")
            if g and c == 0:
                to[g.group(1)] = reg
        self.result = re.sub(r"s\.get (\d+)#5", lambda g: f"s.get {to.get(g.group(1), g.group(1))}#5", self.said)
        self.all = self.wrote | moved
        return f"""import MC.Find.{self.image}.Before.{self.name}
import MC.Find.Chain

/-!
# `{self.function}`, from its first instruction to its return

Written by `tools/call.py`: behind the stretch of `tools/enter.py` the
function moves its result and returns to where `ra` says.
-/

open MC MC.Image.{self.image}
{OPEN}

namespace {self.home}

/-- Back at the caller: the result in the registers of the calling
convention, and of the state `s0` at the first instruction the memory and
every register that the function does not write. -/
def Back (s0 : State) (r : {self.rtype}) (s : State) : Prop :=
  s.pc = s0.get 1#5 &&& 4294967294#32 ∧ Wrote {regs(self.all)} s0 s ∧ {self.result}

set_option maxRecDepth 8000 in
theorem returns {self.binders} (s : State) (h : Before {self.before} s) :
    Gen.Returns ({self.function} {self.given}) fun r => Leads s (Back s r) := by
  refine (called {' '.join(enter.binders(self.binders))} s h).imp fun r hr => Leads.then hr fun u hq => ?_
  obtain ⟨hpc, hw, hv⟩ := hq
  have hload : Loaded u.mem entry code := hw.1 ▸ h.loaded
  have hra : u.get 1#5 = s.get 1#5 := hw.get (by decide)
  walk
  subst_vars
  refine Leads.here ⟨?_, Wrote.then (ys := {regs(moved)}) (zs := {regs(self.all)}) hw ?_ (by decide) (by decide), ?_⟩
  · first | rfl | (tidy; done) | (tidy; rw [hra]; done) | (tidy; rw [hra]; rfl) | (tidy; simp [hra])
  · (repeat (with_reducible first | refine Wrote.jump ?_ _ | refine Wrote.set ?_ (by decide) _)); exact Wrote.none _ _
  · first | (tidy; exact hv) | (tidy; done)

#print axioms returns

end {self.home}
"""


def site(image, f, code, jump, name):
    """The stretch of one call: the instructions before `jump` that set
    the arguments, the call, the function."""
    ops = {a: (op, args) for a, op, args in code}
    order = [a for a, _, _ in code]
    k = order.index(jump) - 1
    if ops[order[k]][0] != "auipc":
        raise ValueError("the call is not an `auipc` and a `jalr`")
    back = order[k + 2]
    first = k
    while first > 0 and ops[order[first - 1]][0] in ("li", "mv", "addi", "addi4spn") and re.match(r"a[0-7],", ops[order[first - 1]][1]):
        first -= 1
    values, set_ = enter.Values(), set()
    for a in order[first:k]:
        values.step(*ops[a])
        set_.add(REG.index(outline.written(*ops[a])))
    term = lambda n: f"({enter.Values.term(values.get(REG[n]))})" if n in set_ else f"s.get {n}#5"
    qualified = lambda t: re.sub(r"(?<![\w.])(Kept|Given|Entry|Row)\b", rf"{f.home}.\1", t)
    lines = [(n, qualified(re.sub(r"s\.get (\d+)#5", lambda g: term(int(g.group(1))), t))) for n, t in f.fields]
    used = sorted({int(n) for _, t in f.fields for n in re.findall(r"s\.get (\d+)#5", t)})
    hv = ", ".join(f"hv{n}" for n in used)
    place = f"first | (simp only [{hv}]; done) | (with_reducible rfl) | (simp only [{hv}]; with_reducible rfl) | (simp only [{hv}]; bv_omega)"
    names = " ".join(enter.binders(f.binders))
    proofs = []
    for n, t in lines:
        if re.search(r"Entry|Row", t):
            proofs.append(f"  · first\n    | (intro j hj; refine (h.{n} j hj).of_word (fun a => hw.word a) hw.1 ?_ rfl; {place})\n"
                          f"    | (intro hh; refine (h.{n} hh).of_word (fun a => hw.word a) hw.1 ?_ rfl; {place})")
        else:
            proofs.append(f"  · first | (with_reducible exact h.{n}) | (simp only [{hv}]; with_reducible exact h.{n})")
    nl = "\n"
    wrote = set_ | {1}
    text = f"""import MC.Find.{f.image}.Back.{f.name}
import MC.Image.{image}
import MC.Find.Chain

/-!
# The call of `{f.function}` at {jump:#x}

Written by `tools/call.py`: from {order[first]:#x}, where the arguments are
set, through the function (`MC.Find.{f.image}`) to {back:#x}, in the form
of a stretch.
-/

open MC MC.Image.{image}
{OPEN}

namespace MC.Find.{image}.{name}

/-- At {order[first]:#x}: both pieces of code are in memory, and what the
function asks for at its first instruction holds of the arguments that
the code is about to set. -/
structure Before {f.binders} (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = {order[first]:#x}#32
  callee : Loaded s.mem MC.Image.{f.image}.entry MC.Image.{f.image}.code
{nl.join(f"  {n} : {t}" for n, t in lines)}

/-- Behind the call: the result in the registers of the calling
convention, and of the state `s0` at {order[first]:#x} the memory and every
register that neither the call nor the function writes. -/
def Behind (s0 : State) (r : {f.rtype}) (s : State) : Prop := s.pc = {back:#x}#32 ∧ Wrote {regs(f.all | wrote)} s0 s ∧ {qualified(f.result)}

set_option maxRecDepth 8000 in
/-- From {order[first]:#x}: where the model's function returns a value, the
machine arrives behind the call with that value. -/
theorem called {f.binders} (s : State) (h : Before {f.before} s) :
    Gen.Returns ({f.function} {f.given}) fun r => Leads s (Behind s r) := by
  have link : Leads s fun w => w.pc = {f.start:#x}#32 ∧ Wrote {regs(wrote)} s w ∧ w.get 1#5 = {back:#x}#32{"".join(f" ∧ w.get {n}#5 = {enter.Values.term(values.get(REG[n]))}" for n in sorted(set_))} := by
    have hl := h.loaded
    have hp := h.pc
    walk_to {f.start:#x}#32
    subst_vars
    refine Leads.here ⟨by tidy, ?_, by tidy{", by tidy" * len(set_)}⟩
    (repeat (with_reducible first | refine Wrote.jump ?_ _ | refine Wrote.set ?_ (by decide) _)); exact Wrote.none _ _
  refine returns_after link fun w hl => ?_
  obtain ⟨hpw, hw, hra{"".join(f", hv{n}" for n in sorted(set_))}⟩ := hl
{nl.join(f"  have hv{n} : w.get {n}#5 = s.get {n}#5 := hw.get (by decide)" for n in used if n not in set_)}
  have hb : {f.home}.Before {f.before} w := by
    refine ⟨by rw [hw.1]; exact h.callee, hpw{", ?_" * len(lines)}⟩
{nl.join("  " + line for p in proofs for line in p.split(nl))}
  refine ({f.home}.returns {names} w hb).imp fun r hr => Leads.then hr fun u hq => ?_
  obtain ⟨hpu, hwu, hk⟩ := hq
  refine Leads.here ⟨?_, Wrote.then (zs := {regs(f.all | wrote)}) hw hwu (by decide) (by decide), hk⟩
  rw [hpu, hra]
  rfl

#print axioms called

end MC.Find.{image}.{name}
"""
    return order[first], back, text, f.all | wrote


def main():
    image, program, home, symbol, stretch = sys.argv[1:6]
    f = Function(home, stretch)
    _, own = outline.function(program, symbol)
    _, code = outline.function(program, enter.SYMBOL)

    def accepted(module, text):
        file = HERE / f"lean/{module}.lean"
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(text)
        done = subprocess.run([HERE / "check.sh", module], capture_output=True, text=True)
        out = done.stdout + done.stderr
        yes = done.returncode == 0 and "error" not in out and "sorry" not in out
        if not yes:
            file.rename(file.with_suffix(".refused"))
        return yes

    def wrong(module, text, written):
        """The same file with one register fewer among those written:
        Lean must refuse it."""
        fewer = text.replace(regs(written), regs(sorted(written)[:-1]))
        yes = accepted(module + "Wrong", fewer)
        for left in (HERE / f"lean/{module}Wrong.lean", HERE / f"lean/{module}Wrong.refused"):
            left.unlink(missing_ok=True)
        return "refused" if not yes else "ACCEPTED"

    enter.checked(f"MC/Find/{home}/Before/{stretch}")
    print("| Call | From, to | Said by Lean | The wrong statement |\n|---|---|---|---|")
    try:
        text = f.back(own)
        yes = accepted(f"MC/Find/{home}/Back/{stretch}", text)
    except ValueError as why:
        print(f"| the function | | {why} | |")
        sys.exit(1)
    control = wrong(f"MC/Find/{home}/Back/{stretch}", text, f.all) if yes else ""
    print(f"| the function `{f.function}` | {f.start:#x} to its return | {'proven' if yes else 'refused'} | {control} |", flush=True)
    failed = not yes or control == "ACCEPTED"
    jumps = [a for a, op, args in code if op == "jalr" and outline.target(args) == f.start]
    for n, jump in enumerate(jumps if yes else []):
        name = f"{stretch}_call{n + 1 if n else ''}"
        try:
            start, back, text, written = site(image, f, code, jump, name)
            yes = accepted(f"MC/Find/{image}/Before/{name}", text)
            control = wrong(f"MC/Find/{image}/Before/{name}", text, written) if yes else ""
            print(f"| `{name}`, at {jump:#x} | {start:#x} to {back:#x} | {'proven' if yes else 'refused'} | {control} |", flush=True)
        except ValueError as why:
            yes, control = False, ""
            print(f"| at {jump:#x} | | {why} | |")
        failed |= not yes or control == "ACCEPTED"
    sys.exit(failed)


if __name__ == "__main__":
    main()
