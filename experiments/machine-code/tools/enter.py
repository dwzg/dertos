"""From the code before a loop to behind it, against the model's function.

A theorem that `tools/find.py` found begins at a loop's first instruction
and assumes what the registers hold there. This tool takes the straight
code before the loop (no branch, no store, nothing that jumps into it),
works out what it leaves in the registers, and writes a second file: the
same assumptions, said of the state before that code; a walk to the
loop; and the loop's theorem joined on. Where the model's function is its
loop called with constants, the theorem is about the function, and what
the code before the loop sets is proven, not assumed.

    enter.py <Image> <program> [<Name> ...]

Lean is the judge, as for the loops: a file is kept if it is accepted.
"""
import os
import pathlib
import re
import subprocess
import sys

import outline
import trial

HERE = pathlib.Path(__file__).resolve().parent.parent
MODEL = HERE.parent.parent / "proofs/DeRTOS/Extracted/DertosCore.lean"
PROOFS = HERE.parent.parent / "proofs/DeRTOS/Proofs"
# The function of the program that the image `<Image>` is: the kernel's entry, or the one named.
SYMBOL = os.environ.get("MC_SYMBOL", "dertos_trap")
REG = outline.REG if isinstance(outline.REG, (list, tuple)) else outline.REG.split()
WORD = 2**32
SIGN = {"add": "+", "sub": "-", "and": "&&&", "or": "|||", "xor": "^^^"}
SHIFT = {"slli": "<<<", "srli": ">>>"}


def r(name):
    return f"{REG.index(name)}#5"


def bracketed(term):
    """The term in brackets, if it is more than one word and not in them."""
    depth = 0
    for k, c in enumerate(term):
        depth += (c == "(") - (c == ")")
        if depth == 0 and k < len(term) - 1:
            return term if re.fullmatch(r"\S+|s0?\.get \d+#5", term) else f"({term})"
    return term


class Values:
    """What straight code leaves in the registers, as terms of the state
    `s` that it began in: a term and a constant added to it."""

    def __init__(self):
        self.held = {}

    def get(self, reg):
        if reg == "zero":
            return (None, 0)
        return self.held.get(reg, (f"s.get {r(reg)}", 0))

    @staticmethod
    def term(value):
        base, c = value
        if base is None:
            return f"{c % WORD}#32"
        return base if c % WORD == 0 else f"{base} + {c % WORD}#32"

    def step(self, op, args):
        """Takes one instruction; `False` if it is none that only writes
        a register from registers and memory."""
        a = [x.strip() for x in args.split("#")[0].split(",")]
        number = lambda x: int(x, 0)
        if op == "li" and len(a) == 2:
            rd, value = a[0], (None, number(a[1]))
        elif op == "lui" and len(a) == 2:
            rd, value = a[0], (None, number(a[1]) << 12)
        elif op == "mv" and len(a) == 2:
            rd, value = a[0], self.get(a[1])
        elif op in ("addi", "addi4spn", "addi16sp"):
            rd, rs, imm = (a[0], a[1], a[2]) if len(a) == 3 else (a[0], a[0], a[1])
            base, c = self.get(rs)
            value = (base, c + number(imm))
        elif op in SIGN:
            rd, x, y = (a[0], a[1], a[2]) if len(a) == 3 else (a[0], a[0], a[1])
            (bx, cx), (by, cy) = self.get(x), self.get(y)
            if op == "add" and bx is None:
                value = (by, cx + cy)
            elif op in ("add", "sub") and by is None:
                value = (bx, cx + cy if op == "add" else cx - cy)
            else:
                value = (f"({bracketed(self.term((bx, cx)))} {SIGN[op]} {bracketed(self.term((by, cy)))})", 0)
        elif op in SHIFT:
            rd, rs, n = (a[0], a[1], a[2]) if len(a) == 3 else (a[0], a[0], a[1])
            base, c = self.get(rs)
            if base is None:
                value = (None, (c << number(n)) if op == "slli" else ((c % WORD) >> number(n)))
            else:
                value = (f"({bracketed(self.term((base, c)))} {SHIFT[op]} {number(n)})", 0)
        elif op in ("lw", "lwsp"):
            m = re.fullmatch(r"(-?\w+)\((\w+)\)", a[1])
            if not m:
                return False
            rd = a[0]
            base, c = self.get(m.group(2))
            where = self.term((base, c + number(m.group(1))))
            value = (f"s.word ({where})", 0)
        else:
            return False
        if rd != "zero":
            self.held[rd] = value
        return True


def stretch(code, head):
    """The straight code that ends before `head`: its first address, and
    what it leaves in the registers."""
    order = [a for a, _, _ in code]
    aimed = {outline.target(args) for _, op, args in code if op in outline.BRANCH or op in ("j", "jal")}
    k = order.index(head)
    first = k
    while first > 0:
        _, op, args = code[first - 1]
        if first != k and order[first] in aimed:
            break
        if not Values().step(op, args):
            break
        first -= 1
    values = Values()
    for _, op, args in code[first:k]:
        values.step(op, args)
    return order[first], values


def binders(text):
    """The names in `(a : T) (b c : U)`, in order."""
    names = []
    for group in re.findall(r"\(([^():]+) : ", text):
        names += group.split()
    return names


def parts(x, n):
    """How the `n` parts of a tuple `x` are written."""
    return [x + ".2" * k + (".1" if k < n - 1 else "") for k in range(n)]


def specification(function, given):
    """What is proven of a function of the model in the proofs of the
    core: the theorem's name, and what it says of the value `r` that the
    function returns, in the names `given` for the function's arguments."""
    short = function.split(".")[-1]
    for file in sorted(PROOFS.glob("*.lean")):
        m = re.search(rf"^theorem {short}_spec (.*?) :\s*{re.escape(function)} ([^⦃]*?)\s*⦃ r =>\s*(.*?) ⦄ := by",
                      file.read_text(), re.M | re.S)
        if m and len(m.group(2).split()) == len(given):
            post = " ".join(m.group(3).split())
            names = dict(zip(m.group(2).split(), given))
            post = re.sub(r"(?<![\w.«])(" + "|".join(re.escape(n) for n in names) + r")(?![\w»])",
                          lambda g: names[g.group(1)], post)
            return f"DeRTOS.Proofs.{short}_spec", post
    raise ValueError("no specification of the model's function is found in the proofs of the core")


def text(image, name, code, free=(), wrong=False):
    """The file for a loop. A field in `free` is not assumed: the code
    before the loop makes it true. With `wrong`, the file says of one
    register that the code leaves four more in it than it does: a
    statement that Lean has to refuse."""
    file = (HERE / f"lean/MC/Find/{image}/{name}.lean").read_text()
    head = int(re.search(r"^# The loop at (0x[0-9a-f]+) against `(\S+)`", file, re.M).group(1), 16)
    first, values = stretch(code, head)
    if first == head:
        raise ValueError("no straight code before the loop")
    wrote_before = sorted(values.held, key=REG.index)

    # The condition at the loop's first instruction.
    m = re.search(r"^structure Head \(s0 : State\) (.*)\(x : (.*)\) \(s : State\) : Prop where\n((?:  .*\n)+)", file, re.M)
    head_binders, xtype, body = m.group(1).strip(), m.group(2), m.group(3)
    fields = [(f.group(1), f.group(2)) for f in re.finditer(r"^  (\w+) : ((?:.*)(?:\n    .*)*)", body, re.M)]

    # The theorem of the loop, and the function of the model that calls it.
    m = re.search(r"^theorem loop (.*?)\n    \(h : R s0 (.*) (\(.*\)) s\) :\n    Gen\.Returns \((\S+) (.*)\) fun r => Leads s \(Q s0 (.*)r\) :=",
                  file, re.M | re.S)
    loop_binders, xtuple, model, call, qnames = m.group(1), m.group(3), m.group(4), m.group(5).split(), m.group(6)
    loop_names = [b for b in binders(loop_binders) if b not in ("s0", "s")]
    function = model.removesuffix("_loop")
    whole = MODEL.read_text()
    at = max(whole.find(f"\ndef {function}\n"), whole.find(f"\ndef {function} "))
    header, _, rest = whole[at:].partition(":= do\n")
    given = rest.split("\n")[0].split()
    if at < 0 or given[:1] != [model] or len(given) - 1 != len(call) or rest.split("\n")[1].strip():
        raise ValueError("the function of the model is not its loop called once")
    params = binders(header)
    said = dict(zip(call, given[1:]))      # the loop's name -> what the function gives
    named = {given: mine for mine, given in said.items() if given in params}
    put = {mine: given for mine, given in said.items() if given not in params}
    if sorted(named) != sorted(params):
        raise ValueError("the function of the model does more than call its loop")
    show = lambda token: put.get(token, token)
    xs = [show(v) for v in xtuple.strip("()").split(", ")]

    # The same, said of the state before the code.
    def moved(field):
        field = field.replace("s0.", "s.")
        for part, value in sorted(zip(parts("x", len(xs)), xs), key=lambda p: -len(p[0])):
            field = field.replace(part, f"({value})" if "#" in value else value)
        def put_in(g):
            reg = REG[int(g.group(2))]
            if reg not in left:
                return g.group(0)
            term = values.term(left[reg])
            return bracketed(term) if bracketed(term) != term or term.startswith("(") else f"({term})" if g.group(1) else term
        field = re.sub(r"(\()?s\.get (\d+)#5(?(1)\))", put_in, field)
        return field.replace("(0#usize).val", "0")

    names = binders(head_binders)
    left = dict(values.held)

    def lines_of():
        """The lines that are assumed, and a proof for every field."""
        kept, proofs = [], []
        for f, field in fields:
            if f in ("loaded", "pc", "wrote"):
                continue
            new = moved(field)
            open_ = "s." in new or bool(re.search(r"\bs\b", new)) or any(re.search(rf"(?<![\w.«]){re.escape(n)}(?![\w»])", new) for n in names + loop_names)
            unfolded = "(simp only [Kept]; tidy; done)" if "\ndef Kept" in file else "(tidy; done)"
            if open_ and f in free:
                proofs.append(f"  · first | (tidy; done) | {unfolded} | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))")
            elif open_:
                kept.append((f, new))
                proofs.append(f"""  · first
    | ((first | (tidy; done) | {unfolded} | (intro a b; exact absurd b (Nat.not_lt_zero _)) | (intro a; exact absurd a (by decide)) | (intro a b; exact absurd a (by decide))); trace "FREE {f}")
    | (tidy; exact h.{f})
    | (have hf := h.{f}; simp only [Kept] at hf ⊢; tidy; exact hf)
    | (tidy; have hf := h.{f}; bv_omega)
        | exact Steps.of_eq h.{f} (by tidy) (by tidy) rfl
    | (intro a b; exact (h.{f} a b).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; exact (h.{f} a).of_word (fun a => by tidy) (by first | rfl | tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a b; exact (h.{f} a b).of_near (by intro d hd; tidy) (by first | (tidy; done) | (tidy; bv_omega)) rfl)
    | (intro a; tidy; exact (by have hf := h.{f} a; bv_omega))
        | exact h.{f}""")
            else:
                proofs.append("  · first\n    | (tidy; done)\n    | rfl\n    | decide\n    | (tidy; simp; done)\n"
                              "    | (tidy; simp [wide]; done)\n"
                              "    | (refine ⟨?_, ?_⟩ <;> (first | (tidy; done) | (tidy; simp [wide]; done)))")
        return kept, proofs

    kept, proofs = lines_of()
    if wrong:
        assumed = dict(fields)
        used = [REG[int(n)] for f, _ in kept for n in re.findall(r"s0?\.get (\d+)#5", assumed[f]) if REG[int(n)] in left]
        if not used:
            raise ValueError("no line that is assumed names a register that the code before the loop sets")
        left[used[0]] = (left[used[0]][0], left[used[0]][1] + 4)
        kept, proofs = lines_of()

    # Behind the loop: what both wrote.
    m = re.search(r"^def Q \(s0 : State\) (.*)\(r : (.*)\) \(s : State\) : Prop :=\s*(.*)$", file, re.M)
    qargs, rtype, q = m.group(1), m.group(2), m.group(3)
    lists = re.findall(r"Wrote(?:In)? \[([^\]]*)\]", q)
    if len(lists) != 1:
        raise ValueError("what the loop leaves is not one list of registers")
    both = sorted({int(x.split("#")[0]) for x in lists[0].split(", ") if x} | {REG.index(x) for x in wrote_before})
    behind = q.replace(f"[{lists[0]}]", "[" + ", ".join(f"{n}#5" for n in both) + "]")
    # Where the loop's theorem names a register of the state it began in:
    # what the code before the loop left there.
    was = lambda n: re.sub(r"\bs\.", "s0.", values.term(values.get(REG[n])))
    places = sorted({int(n) for n in re.findall(r"s0\.get (\d+)#5", q)})
    behind = re.sub(r"s0\.get (\d+)#5", lambda g: bracketed(was(int(g.group(1)))), behind)
    stores = "WroteIn" in q
    # What the code before the loop sets and the loop keeps: there at the end.
    kept_by_loop = {int(x.split("#")[0]) for x in lists[0].split(", ") if x}
    copies = [n for n in sorted(REG.index(x) for x in wrote_before) if n not in kept_by_loop]
    known = sorted(set(places) | set(copies))
    left = " ∧ ".join(f"s.get {n}#5 = {was(n)}" for n in copies) or "True"
    left_proof = ", ".join(f"(hw2.get (by decide)).trans he{n}" for n in copies) or "trivial"
    join = ("(by rw [" + ", ".join(f"← he{n}" for n in places) + "]; exact WroteIn.after hw hw2 (by decide) (by decide))"
            if stores else "Wrote.then hw hw2 (by decide) (by decide)")
    equal = "".join(f" ∧ u.get {n}#5 = {values.term(values.get(REG[n]))}" for n in known)
    leaves = re.search(r"s\.pc = (0x[0-9a-f]+)#32", q).group(1)

    args = " ".join(f"({n} : {t})" for n, t in re.findall(r"\((\S+) : ([^()]+(?:\([^()]*\))?[^()]*)\)", loop_binders)
                    if n in loop_names and n not in put)
    if sorted(binders(args)) != sorted(n for n in loop_names if n not in put):
        raise ValueError("the arguments of the loop's theorem are not read")
    head_names = " ".join(names)
    arg_names = " ".join(binders(args))
    given = [named[p] for p in params]
    proven, post = specification(function, given)
    xterm = "(" + ", ".join(xs) + ")"
    nl = "\n"
    return f"""import MC.Find.{image}.{name}
import MC.Find.Entered
import MC.Find.Meets
import DeRTOS.Proofs.Kernel

/-!
# From {first:#x} to behind the loop at {head:#x}, against `{function}`

Written by `tools/enter.py`. The code from {first:#x} to the loop is straight
and stores nothing; it writes `{'`, `'.join(wrote_before)}`. `Before` is what the loop's theorem
assumes at the loop, said of the state at {first:#x}; what that code sets
itself is not in it.
-/

open MC MC.Image.{image}
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.{image}.{name}

/-- At {first:#x}, before the code that leads to the loop. -/
structure Before {args} (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = {first:#x}#32
{"".join(f"  {f} : {new}{nl}" for f, new in kept)}
/-- Behind the loop: the result of the model's function in the registers,
and of the state `s0` at {first:#x} the memory and every register that
neither the code before the loop nor the loop writes. -/
def Behind (s0 : State) {qargs}(r : {rtype}) (s : State) : Prop := {behind}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- The code before the loop leads to the loop's first instruction, in
the state that the loop's theorem asks for. -/
theorem reaches {args} (s : State) (h : Before {arg_names} s) :
    Leads s fun u => Head u {head_names} {xterm} u ∧ Wrote [{", ".join(r(x) for x in wrote_before)}] s u{equal} := by
  have hload := h.loaded
  have hpc := h.pc
  walk_to {head:#x}#32
  subst_vars
  refine Leads.here ?_
  try beta_reduce
  refine ⟨⟨by is_loaded, by tidy, {"WroteIn" if stores else "Wrote"}.none _ {"_ _ " if stores else ""}_{", ?_" * (len(fields) - 3)}⟩, ?_{", ?_" * len(known)}⟩
{nl.join(proofs)}
  · (repeat (with_reducible first | refine Wrote.jump ?_ _ | refine Wrote.set ?_ (by decide) _)); exact Wrote.none _ _
{"".join("  · tidy" + nl for _ in known)}
/-- From {first:#x}: where the model's function returns a value, the
machine arrives behind the loop with that value. -/
theorem called {args} (s : State) (h : Before {arg_names} s) :
    Gen.Returns ({function} {" ".join(given)}) fun r => Leads s (Behind s {qnames}r) := by
  unfold {function}
  exact returns_after (reaches {arg_names} s h) fun u ⟨hu, hw{"".join(f", he{n}" for n in known)}⟩ =>
    (loop {" ".join(show(n) for n in loop_names)} u u (Or.inl hu)).imp fun r hr =>
      Leads.then hr fun v ⟨hpc, hw2, hv⟩ => Leads.here ⟨hpc, {join}, hv⟩

/-- What the code before the loop sets and the loop does not write:
behind the loop as the code before it left it, said of the state `s0`
at {first:#x}. -/
def Left (s0 s : State) : Prop := {left}

/-- `called`, and what the registers that the loop keeps hold. -/
theorem leaves {args} (s : State) (h : Before {arg_names} s) :
    Gen.Returns ({function} {" ".join(given)}) fun r => Leads s fun u => Behind s {qnames}r u ∧ Left s u := by
  unfold {function}
  exact returns_after (reaches {arg_names} s h) fun u ⟨hu, hw{"".join(f", he{n}" for n in known)}⟩ =>
    (loop {" ".join(show(n) for n in loop_names)} u u (Or.inl hu)).imp fun r hr =>
      Leads.then hr fun v ⟨hpc, hw2, hv⟩ => Leads.here ⟨⟨hpc, {join}, hv⟩, {left_proof}⟩

section
open DeRTOS.Spec DeRTOS.Proofs

/-- With what is proven of the source: from {first:#x} the model's
function returns a value, the specification of the core holds of it
(`{proven.split(".")[-1]}`), and the machine arrives behind the loop with it. -/
theorem computes {args} (s : State) (h : Before {arg_names} s) :
    {function} {" ".join(given)} ⦃ r =>
      ({post}) ∧ Leads s (Behind s {qnames}r) ⦄ :=
  meets ({proven} {" ".join(given)}) (called {arg_names} s h)

end

#print axioms computes
#print axioms leaves

end MC.Find.{image}.{name}
"""


def checked(module):
    """Has Lean check a file of the search that a trial imports, after
    the files of the search that it imports, if it is newer than what
    Lean made of it."""
    source, made = HERE / f"lean/{module}.lean", HERE / f"lean/build/{module}.olean"
    for other in re.findall(r"^import (MC\.Find\.\S+)$", source.read_text(), re.M):
        checked(other.replace(".", "/"))
    if not made.exists() or made.stat().st_mtime < source.stat().st_mtime:
        subprocess.run([HERE / "check.sh", module], check=True, capture_output=True)


def main():
    image, program = sys.argv[1:3]
    only = sys.argv[3:]
    _, code = outline.function(program, SYMBOL)
    files = sorted(p.stem for p in (HERE / f"lean/MC/Find/{image}").glob("*.lean"))
    cases, lines = [], []
    for name in files:
        if only and name not in only:
            continue
        checked("MC/Find/Entered")
        checked("MC/Find/Meets")
        checked(f"MC/Find/{image}/{name}")
        try:
            cases.append((name, text(image, name, code)))
        except ValueError as why:
            lines.append(f"| `{name}` | | {why} |")

    def said(module, lean):
        """What Lean prints for the file, or `None` if it does not end."""
        t = trial.Trial(module, lean)
        try:
            run = subprocess.run([HERE / "check.sh", module], capture_output=True, text=True, timeout=900,
                                 env={**os.environ, "MC_OVER": t.over.name})
        except subprocess.TimeoutExpired:
            return None
        out = run.stdout + run.stderr
        return out if run.returncode == 0 and "error" not in out and "sorry" not in out else False

    def verdict(case):
        """The file with every field assumed; then without those that
        Lean showed from the code alone."""
        name, lean = case
        module = f"MC/Find/{image}/Before/{name}"
        out = said(module, lean)
        if not out:
            return out, lean, "none"
        free = set(re.findall(r"^FREE (\w+)$", out, re.M))
        less = text(image, name, code, free)
        if free and said(module, less):
            lean = less
        # A statement that is wrong has to be refused.
        try:
            control = said(module, text(image, name, code, free, wrong=True))
        except ValueError:
            control = "none"
        return True, lean, control

    failed = False
    for (name, _), (yes, lean, control) in zip(cases, trial.each(cases, verdict)):
        first = re.search(r"^# From (0x[0-9a-f]+)", lean, re.M).group(1)
        fields = len(re.search(r"^structure Before.*?\n\n", lean, re.M | re.S).group(0).splitlines()) - 4
        lines.append(f"| `{name}` | {first} | {'proven' if yes else 'refused' if yes is False else 'not ended'} | {fields} | "
                     f"{'none' if control == 'none' else 'refused' if control is False else 'not ended' if control is None else 'ACCEPTED'} |")
        print(lines[-1], flush=True)
        if control not in (False, "none"):
            failed = True
        if yes:
            file = HERE / f"lean/MC/Find/{image}/Before/{name}.lean"
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_text(lean)
        else:
            failed = True
    print("\n| Loop | From | Said by Lean, or why it is not tried | Lines assumed | The wrong statement |\n|---|---|---|---|---|")
    print("\n".join(sorted(lines)))
    sys.exit(failed)


if __name__ == "__main__":
    main()
