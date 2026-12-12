"""Where the kernel reads the arguments of a function that the compiler
put into its caller, from values that it keeps twice.

`tools/whole.py` proves such a copy from its first stretch to the place
where the caller goes on. Before that the caller reads the arguments,
each from a value kept twice (`Twice<T>`: the value, then its mirror with
every bit inverted), and compares the two: in place, or in a call of
`Kernel::read`, which halts the system where they do not fit. This tool
joins that code with the copy's theorems. From the first read on, the
caller goes on exactly where every value read is intact and the model's
function answers true; otherwise it enters the board's halt, with the
reason that the code gives it. Where it goes on, the theorem also says
what each register holds that the code loaded a value read or a constant
into and the copy leaves alone: what comes after uses some of them.

    reads.py <Image> <program> <function> <Image of the called read>

Which words are a value and its mirror comes from the layout of
`Twice<T>` in the debug information, for the type `T` of the argument in
the model; the number of the reason, and its name, from the enumeration
`Halt`. The code's own comparisons are not read: Lean judges whether they
are the ones the statement says.
"""
import pathlib
import re
import subprocess
import sys

import enter
import hints
import outline
import whole

HERE = enter.HERE
REG = enter.REG
RUST = {"Usize": "usize", "U64": "u64", "U32": "u32"}
LIMIT = 16      # instructions from a branch to the call of the halt


def regs(rs):
    return "[" + ", ".join(f"{r}#5" for r in sorted(rs)) + "]"


def place(term):
    """The address of a word that a term loads: its base, and the number
    added to it."""
    m = re.fullmatch(r"s\.word \((.*?)(?: \+ (\d+)#32)?\)", term)
    if not m:
        return None
    base, c = m.group(1), int(m.group(2) or 0)
    if (k := re.fullmatch(r"(\d+)#32", base)):
        return None, int(k.group(1)) + c
    return base, c


def word(base, c):
    if base is None:
        return f"s.word ({c % enter.WORD:#x}#32)"
    return f"s.word ({base} + {c % enter.WORD}#32)" if c else f"s.word ({base})"


class Arm:
    """One theorem of the copy in its caller: an arm of a `match`."""

    def __init__(self, image, stem):
        self.stem = stem
        self.module = f"MC/Find/{image}/Inline/{stem}"
        text = (HERE / f"lean/{self.module}.lean").read_text()
        self.namespace = re.search(r"^namespace (\S+)", text, re.M).group(1)
        m = re.search(r"^structure Before (.*?) : Prop where\n(.*?)\n\n", text, re.M | re.S)
        self.params = [n for n in enter.binders(m.group(1)) if n != "s"]
        self.fields = []
        for line in m.group(2).split("\n"):
            g = re.fullmatch(r"  (\w+) : (.*)", line)
            if not g:
                raise ValueError(f"a line of `{stem}.Before` that is not read: {line}")
            self.fields.append((g.group(1), g.group(2)))
        back = re.search(r"^def Back \(s0 : State\) \(r : Bool\) \(s : State\) : Prop :=\n"
                         r"  s\.pc = \(if r then (0x[0-9a-f]+)#32 else (0x[0-9a-f]+)#32\) ∧ (.*)$", text, re.M)
        if not back:
            raise ValueError(f"`{stem}` does not end where its result says")
        self.on, self.off = int(back.group(1), 16), int(back.group(2), 16)
        g = re.fullmatch(r"(WroteIn|WroteAll|Wrote) \[([^\]]*)\] (.*)s0 s", back.group(3))
        self.kind, self.area = g.group(1), g.group(3).strip()
        self.wrote = {int(x.split("#")[0]) for x in g.group(2).split(",")}
        comp = re.search(r"^theorem computes .*?:\n    (\S+) (.*?) ⦃ r =>\n      \(r = true ↔ (.*?)\) ∧ Leads s \(Back s r\) ⦄",
                         text, re.M | re.S)
        self.model, self.call, self.meaning = comp.group(1), comp.group(2), comp.group(3)
        self.pc = int(dict(self.fields)["pc"].split()[2].removesuffix("#32"), 16)


class Reads:
    """The code from the first read to the copy, and what it reads."""

    def __init__(self, image, program, function, read_image):
        self.image, self.function, self.read_image = image, function, read_image
        stem = whole.short(function).capitalize()
        stems = sorted(p.stem for p in (HERE / f"lean/MC/Find/{image}/Inline").glob(f"{stem}*.lean"))
        self.arms = [Arm(image, s) for s in stems]
        if len(self.arms) != 2 or len({a.pc for a in self.arms}) != 1:
            raise ValueError("not two arms of a `match` with one first stretch")
        self.name = stem
        _, self.code = outline.function(program, enter.SYMBOL)
        self.at = {a: (op, args) for a, op, args in self.code}
        self.after = {a: b for (a, _, _), (b, _, _) in zip(self.code, self.code[1:])}
        self.start = self.arms[0].pc
        self.first = self.back(self.start)
        self.forward(program)
        self.layouts(program)
        self.arguments()

    # The code.

    def succ(self, a, op, args):
        if op in outline.BRANCH:
            return [self.after.get(a), outline.target(args)]
        if op == "j" or (op == "jal" and args.startswith("zero")):
            return [outline.target(args)]
        if op in ("jr", "ret", "mret") or (op == "jalr" and args.startswith("zero")):
            return []
        return [self.after.get(a)]

    def back(self, head):
        """Back from `head` through code that only one way reaches, to
        where the loop before it is left."""
        preds = {a: [] for a in self.at}
        for a, op, args in self.code:
            for b in self.succ(a, op, args):
                if b in preds:
                    preds[b].append(a)
        a = head
        while len(preds[a]) == 1:
            q = preds[a][0]
            op, args = self.at[q]
            if op in outline.BRANCH and outline.target(args) <= q and self.after[q] == a:
                break
            a = q
        return a

    @staticmethod
    def called(args):
        m = re.search(r"<(\S+)>", args)
        return m.group(1) if m else ""

    def halt_from(self, a):
        """The halt's entry, the register of its reason and the reason, if
        the code from `a` goes straight to a call of the board's halt."""
        v = enter.Values()
        for _ in range(LIMIT):
            if a not in self.at:
                return None
            op, args = self.at[a]
            if op == "j" or (op == "jal" and args.startswith("zero")):
                a = outline.target(args)
                continue
            if op == "jalr" and args.startswith("ra,"):
                if "Board4halt" not in self.called(args):
                    return None
                fixed = [(n, v.held[n][1]) for n in ("a0", "a1", "a2", "a3") if n in v.held and v.held[n][0] is None]
                if len(fixed) != 1:
                    raise ValueError(f"the reason of the halt at {a:#x} is not one constant")
                return outline.target(args), REG.index(fixed[0][0]), fixed[0][1]
            if op in outline.BRANCH:
                return None
            v.step(op, args)
            a = self.after[a]
        return None

    def forward(self, program):
        """What the way from the first read to the copy leaves in the
        registers, with the calls on it and the halts beside it."""
        v, lost, wrote = enter.Values(), set(), set()
        self.calls, self.checks, halts = [], 0, set()
        a = self.first
        while a != self.start:
            if a not in self.at:
                raise ValueError(f"the way from {self.first:#x} leaves the code at {a:#x}")
            op, args = self.at[a]
            if op in outline.BRANCH:
                t, f = outline.target(args), self.after[a]
                ht, hf = self.halt_from(t), self.halt_from(f)
                if (ht is None) == (hf is None):
                    raise ValueError(f"the branch at {a:#x} does not go to the halt on one side")
                halts.add(ht or hf)
                self.checks += 1
                a = f if ht else t
                continue
            if op == "j" or (op == "jal" and args.startswith("zero")):
                a = outline.target(args)
                continue
            if op == "jalr" and args.startswith("ra,"):
                entry = outline.target(args)
                symbol = self.called(args)
                if "4read" not in symbol:
                    raise ValueError(f"a call at {a:#x} of `{symbol}`, which is not a read")
                _, own = outline.function(program, symbol)
                written, halt = self.callee(own)
                halts.add(halt)
                args_ = {n: v.get(REG[n]) for n in range(10, 18)}
                self.calls.append((a, entry, {n: enter.Values.term(x) for n, x in args_.items() if REG[n] not in lost},
                                   written, own))
                for n in written:
                    lost.add(REG[n])
                    wrote.add(n)
                wrote.add(1)
                v.held["ra"] = (None, self.after[a])
                lost.discard("ra")
                a = self.after[a]
                continue
            r_ = outline.written(op, args)
            if not v.step(op, args) and r_:
                lost.add(r_)
            elif r_:
                lost.discard(r_)
            if r_ and r_ != "zero":
                wrote.add(REG.index(r_))
            a = self.after[a]
        if len(self.calls) != 1:
            raise ValueError(f"{len(self.calls)} calls of a read before the copy, not one")
        if self.calls[0][0] + 4 != self.start:
            raise ValueError("the call of the read does not return to the copy")
        off = self.halt_from(self.arms[0].off)
        if off is None:
            raise ValueError("the copy's false end does not go to the halt")
        halts.add(off)
        if len(halts) != 1:
            raise ValueError("the halts are not all the same call with the same reason")
        self.halt, self.why_reg, self.why = halts.pop()
        self.values = {REG.index(n): enter.Values.term(x) for n, x in v.held.items() if n not in lost}
        self.wrote = wrote

    def callee(self, own):
        """The registers that the read writes where it returns, and its
        halt."""
        at = {a: (op, args) for a, op, args in own}
        after = {a: b for (a, _, _), (b, _, _) in zip(own, own[1:])}
        a, written, halt = own[0][0], set(), None
        while True:
            op, args = at[a]
            if op == "jr" and args == "ra" or op == "ret":
                return written, halt
            if op in outline.BRANCH:
                t = outline.target(args)
                saved = self.at, self.after
                self.at, self.after = {**self.at, **at}, {**self.after, **after}
                halt = self.halt_from(t)
                self.at, self.after = saved
                if halt is None:
                    raise ValueError("a branch in the read that does not go to the halt")
                a = after[a]
                continue
            if (r_ := outline.written(op, args)) and r_ != "zero":
                written.add(REG.index(r_))
            a = after[a]

    # The debug information.

    def layouts(self, program):
        dies = hints.dies(program).values()
        self.twice = {}
        for d in dies:
            m = re.fullmatch(r"Twice<(\w+)>", d.name() or "")
            if d.tag == "DW_TAG_structure_type" and m:
                members = {c.name(): int(c.attrs["DW_AT_data_member_location"], 16)
                           for c in d.children if c.tag == "DW_TAG_member"}
                self.twice[m.group(1)] = (members["is"], members["not"], int(d.attrs["DW_AT_byte_size"], 16) // 2)
        halt = next((d for d in dies if d.tag == "DW_TAG_enumeration_type" and d.name() == "Halt"), None)
        if halt is None:
            raise ValueError("no enumeration `Halt` in the debug information")
        names = {int(c.attrs["DW_AT_const_value"], 0): c.name() for c in halt.children if c.tag == "DW_TAG_enumerator"}
        if self.why not in names:
            raise ValueError(f"the reason {self.why} of the halt is no `Halt`")
        self.why_name = names[self.why]

    # The arguments.

    def arguments(self):
        """Each argument whose register the code before the copy loads: the
        words of its first copy, and of the mirror."""
        kinds, _ = whole.header(self.function)
        none_arm = next(a for a in self.arms if "none" in a.call.split())
        self.match = kinds
        names = list(kinds)
        picked = names[none_arm.call.split().index("none")] if "none" in none_arm.call.split() else None
        if picked is None:
            raise ValueError("no arm of the `match` is `none`")
        self.picked = picked
        mentioned = lambda rhs: {int(x) for x in re.findall(r"\.get (\d+)#5", rhs)}
        self.args = {}
        for n, rhs in none_arm.fields:
            here = mentioned(rhs) & self.wrote
            if not here or n in ("pc", "loaded"):
                continue
            if re.fullmatch(r"s\.get (\d+)#5 = (\d+)#32", rhs):
                r_, c = re.fullmatch(r"s\.get (\d+)#5 = (\d+)#32", rhs).groups()
                self.args[picked] = ([int(r_)], kinds[picked], int(c))
                continue
            who = [k for k in names if re.search(rf"(?<![\w.]){k}\.val(?!\w)", rhs)]
            if len(who) != 1:
                raise ValueError(f"the line `{n}` names a loaded register but no one argument")
            self.args[who[0]] = (sorted(here, key=lambda r_: rhs.index(f".get {r_}#5")), kinds[who[0]], None)
        self.pairs, self.inline_pairs, self.call_pairs = [], [], []
        call_words = {place(t) for t in self.calls[0][2].values() if place(t)}
        for k, (rs, kind, _) in self.args.items():
            t = RUST.get(kind.removeprefix("Option ").strip("() ").removeprefix("Std."))
            if t not in self.twice:
                raise ValueError(f"no `Twice<{t}>` for `{k}` in the debug information")
            is_at, not_at, size = self.twice[t]
            if is_at != 0 or len(rs) != size // 4:
                raise ValueError(f"`{k}` is not the words of a `Twice<{t}>`")
            first = place(self.values.get(rs[0], ""))
            if first is None:
                raise ValueError(f"`{k}` is not loaded from memory")
            for j, r_ in enumerate(rs):
                if place(self.values.get(r_, "")) != (first[0], first[1] + 4 * j):
                    raise ValueError(f"the words of `{k}` do not lie one after the other")
            pairs = [((first[0], first[1] + 4 * j), (first[0], first[1] + not_at + 4 * j)) for j in range(len(rs))]
            self.pairs += pairs
            (self.call_pairs if all(p in call_words and q in call_words for p, q in pairs) else self.inline_pairs).extend(pairs)
        if len(self.inline_pairs) != 1:
            raise ValueError(f"{len(self.inline_pairs)} words compared in place, not one")
        self.pairs = self.inline_pairs + self.call_pairs

    # The texts.

    def read_text(self, wrong=False):
        """`Kernel::read<T>`: it returns where every word of the mirror is
        the first copy's, inverted, and halts otherwise."""
        _, entry, args, written, own = self.calls[0]
        by_place = {place(t): n for n, t in args.items() if place(t)}
        fits = []
        for p, q in self.call_pairs:
            if p not in by_place or q not in by_place:
                raise ValueError("a word of a value is not an argument of the read")
            fits.append((by_place[q], by_place[p]))
        if wrong:       # the mirror of the one word is said of the other
            fits = [(fits[0][0], fits[-1][1])] + fits[1:-1] + [(fits[-1][0], fits[0][1])] if len(fits) > 1 else [(fits[0][0], fits[0][0])]
        fit = " ∧ ".join(f"s.get {q}#5 = ~~~ s.get {p}#5" for q, p in fits)
        js = " ".join(f"j{n}" for n in sorted(written))
        state = "s"
        for n in sorted(written):
            state = f"({state}.set {n}#5 j{n})"
        ns = f"MC.Find.{self.image}.Read"
        return f'''import MC.Image.{self.read_image}
import MC.Find.Twice

/-!
# `Kernel::read`, as the kernel calls it before `{self.function}`

Written by `tools/reads.py`. The function gets the two copies of a value
kept twice in registers, returns where every word of the second is the
first's inverted, and otherwise enters the board's halt (at {self.halt:#x}) with
the reason {self.why} (`Halt::{self.why_name}`) in register {self.why_reg}.
-/

open MC MC.Image.{self.read_image}

namespace {ns}

theorem read (s : State) (hload : Loaded s.mem entry code) (hpc : s.pc = {entry:#x}#32) :
    Leads s fun u =>
      ({fit} →
        ∃ {js}, u = {state}.jump (s.get 1#5 &&& ~~~1#32)) ∧
      (¬ ({fit}) →
        u.pc = {self.halt:#x}#32 ∧ u.get {self.why_reg}#5 = {self.why}#32) := by
  walk_all {self.halt:#x}#32
  all_goals (arrive; subst_vars)
  all_goals first
    | (rename_i hf
       refine ⟨fun _ => ⟨_, _, rfl⟩, fun hn => (hn ?_).elim⟩
       simp only [and_ones, mirror_iff] at hf
       exact hf)
    | (rename_i hf
       refine ⟨fun hm => (hf ?_).elim, fun _ => by first | trivial | exact ⟨by tidy, by tidy⟩⟩
       simp only [and_ones, mirror_iff]
       exact hm)

#print axioms read

end {ns}
'''

    def substituted(self, rhs):
        """A line of the copy's `Before`, said of the state at the first
        read: a register that the code before writes is its value."""
        def one(g):
            r_ = int(g.group(1))
            if r_ in self.wrote:
                if r_ not in self.values:
                    raise ValueError(f"the copy needs register {r_}, which is not known at its start")
                return self.values[r_]
            return g.group(0)
        return re.sub(r"s\.get (\d+)#5", one, rhs)

    def text(self, wrong=False):
        arm0 = next(a for a in self.arms if "none" in a.call.split())
        picked, (cur_regs, _, sentinel) = self.picked, self.args[self.picked]
        cur_word = word(*place(self.values[cur_regs[0]]))
        # The lines of the statement at the first read.
        lines, by_text = [], {}
        for arm in self.arms:
            for n, rhs in arm.fields:
                if n in ("loaded", "pc") or set(map(int, re.findall(r"\.get (\d+)#5", rhs))) & set(cur_regs):
                    continue
                said = self.substituted(rhs)
                if said not in by_text:
                    if any(o == n for o, _ in lines):
                        n = f"{n}_{arm.stem.lower()}"
                    by_text[said] = n
                    lines.append((n, said))
        intact = []
        for k, ((b, c), (b2, c2)) in enumerate(self.pairs):
            if wrong and k == 0:
                c2 += 4
            intact.append(f"{word(b2, c2)} = ~~~ {word(b, c)}")
        intact_text = " ∧\n  ".join(intact)
        params = " ".join(self.match)
        binders = " ".join(f"({k} : {self.binder(k)})" for k in self.match)
        meaning = re.sub(r"(?<![\w.])none(?![\w])", picked, arm0.meaning)
        written = self.wrote
        zs = sorted(written | arm0.wrote)
        area = arm0.area.replace("s0.", "s.")
        concl = (f"{arm0.kind} {regs(zs)} {area} s u" if arm0.kind != "Wrote" else f"Wrote {regs(zs)} s u")
        call_at, read_entry, call_args, read_wrote, _ = self.calls[0]
        ret = call_at + 4
        need = sorted({int(x) for _, rhs in arm0.fields + self.arms[1].fields
                       for x in re.findall(r"\.get (\d+)#5", rhs)} & (written - set(read_wrote) - {1}))
        # The registers that hold a constant or a word read from the start
        # where the copy begins, which the copy leaves alone: they hold it
        # where the caller goes on.
        consts = sorted(n for n, term in self.values.items() if re.fullmatch(r"\d+#32|s\.word \([^()]*\)", term)
                        and n in written - set(read_wrote) - {1} and not any(n in a.wrote for a in self.arms))
        need = sorted(set(need) | set(consts))
        mentioned_kept = sorted({int(x) for a in self.arms for _, rhs in a.fields
                                 for x in re.findall(r"\.get (\d+)#5", rhs)} - written)
        (ib, ic), (nb, nc) = self.inline_pairs[0]
        inline_fit = f"{word(nb, nc)} = ~~~ {word(ib, ic)}"
        facts = [f"w.get 1#5 = {ret:#x}#32"]
        facts += [f"w.get {n}#5 = {call_args[n]}" for n in sorted(call_args) if n in (10, 11, 12, 13, 14, 15, 16, 17)
                  and any(place(call_args[n]) == p for pr in self.call_pairs for p in pr)]
        facts += [f"w.get {n}#5 = {self.values[n]}" for n in need]
        fact_names = ["h1"] + [f"h{re.match(r'w.get (\d+)', f).group(1)}" for f in facts[1:]]
        call_fact_names = [f"h{n}" for n in sorted(call_args) if f"w.get {n}#5 = {call_args[n]}" in facts]
        post = " ∧\n        ".join(facts)
        ks = [f"hk{r_}" for r_ in mentioned_kept]
        kept_facts = "\n".join(f"  have hk{r_} : u0.get {r_}#5 = s.get {r_}#5 := hwu.get (by decide)" for r_ in mentioned_kept)
        val_facts = "\n".join(f"  replace h{n} : u0.get {n}#5 = {self.values[n]} := by rw [← hu0]; tidy; first | done | exact h{n}"
                              for n in need)
        simp_set = ", ".join(ks + [f"h{n}" for n in need] + ["hwu.word"])
        state = "w"
        for n in sorted(read_wrote):
            state = f"({state}.set {n}#5 j{n})"
        out = []
        for arm in self.arms:
            value = re.search(rf"(?<![\w.])(none|\(some \w+\))", arm.call).group(1).strip("()")
            fields = []
            for n, rhs in arm.fields:
                if n == "loaded":
                    fields.append("by rw [hwu.1]; exact h.loaded")
                elif n == "pc":
                    fields.append("hpu")
                elif set(map(int, re.findall(r"\.get (\d+)#5", rhs))) & set(cur_regs):
                    part = ".1" if "≠" in rhs else ".2" if ".toNat" in rhs else ""
                    fields.append(f"by rw [h{cur_regs[0]}]; exact hcur{part}")
                else:
                    mine = by_text[self.substituted(rhs)]
                    if rhs.startswith("∀ j"):
                        fields.append(f"by intro j hj; refine (h.{mine} j hj).of_word (fun a => hwu.word a) hwu.1 ?_ rfl; simp only [{simp_set}]")
                    elif rhs.startswith("∀ h"):
                        fields.append(f"by intro hh; refine (h.{mine} hh).of_word (fun a => hwu.word a) hwu.1 ?_ rfl; simp only [{simp_set}]")
                    else:
                        fields.append(f"by first | (with_reducible exact h.{mine}) | (rw [hwu.1]; with_reducible exact h.{mine}) | (simp only [{simp_set}]; with_reducible exact h.{mine})")
            args = " ".join(p if p != "s" else "u0" for p in arm.params) + " u0"
            built = ",\n        ".join(f"({f})" for f in fields)
            if arm.kind == "WroteIn":
                frame = ("      have hl := hloaded.wrote_in hwv (by have := hb.code_frame; simp only ["
                         + ", ".join(ks) + "] at this; exact this)")
            elif arm.kind == "WroteAll":
                # The words stored lie in the area that the code is apart from.
                frame = ("      have hcf := hb.code_frame\n"
                         f"      simp only [{', '.join(ks)}] at hcf\n"
                         "      have hl := hloaded.wrote_in (hwv.within (by\n"
                         "        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]\n"
                         "        repeat' apply And.intro\n"
                         "        all_goals bv_omega)) hcf")
            else:
                frame = "      have hl : Loaded v.mem entry code := by rw [hwv.1]; exact hloaded"
            then = {"WroteIn": "WroteIn.after", "WroteAll": "WroteAll.then"}.get(arm.kind, "Wrote.then")
            if arm.kind == "WroteAll":
                then += " (hwu.all _) hwv"
            else:
                then += " hwu hwv"
            kept = "".join(f", (hwv.get (by decide)).trans h{n}" for n in consts)
            rw_area = f"    simp only [{', '.join(ks)}] at hwv\n" if arm.kind != "Wrote" else ""
            out.append(f'''  | {value} =>
    have hb : {arm.namespace}.Before {args} :=
      ⟨{built}⟩
    obtain ⟨r, _, hr1, hr2⟩ := returned ({arm.namespace}.computes {args} hb)
    refine Leads.then hr2 fun v hv => ?_
    obtain ⟨hpv, hwv⟩ := hv
{rw_area}    cases r
    · simp only [Bool.false_eq_true, ↓reduceIte] at hpv
{frame}
      walk_all {self.halt:#x}#32
      all_goals (arrive; first
        | exact ⟨fun hh => absurd (hr1.mpr hh.2) (by decide), fun _ => ⟨by tidy, by tidy⟩⟩
        | exact ⟨fun hh => absurd (hr1.mpr hh.2) (by decide), fun _ => trivial⟩)
    · refine Leads.here ⟨fun _ => ⟨by simpa using hpv, {then} (by decide) (by decide){kept}⟩, fun hn => (hn ⟨hi, hr1.mp rfl⟩).elim⟩''')
        cases_text = "\n".join(out)
        held = "".join(f" ∧ u.get {n}#5 = {self.values[n]}" for n in consts)
        before_lines = "\n".join(f"  {n} : {rhs}" for n, rhs in lines)
        imports = "\n".join(f"import {a.module.replace('/', '.')}" for a in self.arms)
        ns = f"MC.Find.{self.image}.Read{self.name}"
        fit_rw = ", ".join(call_fact_names)
        return f'''{imports}
import MC.Find.{self.image}.Resumed.Read

/-!
# `{self.function}` in its caller, from the reads of its arguments to where the caller goes on

Written by `tools/reads.py`. Before the copy of the function, the caller
reads {", ".join(f"`{k}`" for k in self.args)} from where it keeps each twice: the value, and
its mirror with every bit inverted (`Twice`, in the layout of the debug
information). From the first read on (at {self.first:#x}), the caller goes on
at {arm0.on:#x} exactly where every value is intact and the model's function
answers true; otherwise it enters the board's halt (at {self.halt:#x}) with
the reason {self.why} (`Halt::{self.why_name}`) in register {self.why_reg}.
-/

open MC MC.Image.{self.image}
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace {ns}

open DeRTOS.Spec DeRTOS.Proofs

/-- At the first read: the two copies of each value where the kernel
keeps them, and what the copy of the function asks of the rest. -/
structure Before {binders} (s : State) : Prop where
  loaded : Loaded s.mem entry code
  read : Loaded s.mem MC.Image.{self.read_image}.entry MC.Image.{self.read_image}.code
  pc : s.pc = {self.first:#x}#32
  {picked} : OrNone {sentinel}#32 ({cur_word}) {picked}
{before_lines}

/-- Every word of the second copy of each value is the first's, inverted. -/
def Intact (s : State) : Prop :=
  {intact_text}

/-- The board's halt, entered with `Halt::{self.why_name}`. -/
def Halted (s : State) : Prop := s.pc = {self.halt:#x}#32 ∧ s.get {self.why_reg}#5 = {self.why}#32

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6400000 in
/-- From the first read, the caller goes on where the values are intact and
the model's function answers true, and halts otherwise. -/
theorem resumes {binders} (s : State) (h : Before {params} s) :
    Leads s fun u =>
      (Intact s ∧ {meaning} →
        u.pc = {arm0.on:#x}#32 ∧ {concl}{held}) ∧
      (¬ (Intact s ∧ {meaning}) → Halted u) := by
  have link : Leads s fun w =>
      (¬ {inline_fit} ∧ Halted w) ∨
      ({inline_fit} ∧ w.pc = {read_entry:#x}#32 ∧
        Wrote {regs(written)} s w ∧
        {post}) := by
    have hl := h.loaded
    have hp := h.pc
    walk_all {read_entry:#x}#32, {self.halt:#x}#32
    all_goals (arrive; subst_vars)
    all_goals first
      | (rename_i hf; refine Or.inr ⟨mirror_iff.mp hf, ?_⟩
         repeat (with_reducible refine And.intro ?_ ?_)
         all_goals first
           | (tidy; done)
           | ((repeat (with_reducible first | refine Wrote.jump ?_ _ | refine Wrote.set ?_ (by decide) _)); exact Wrote.none _ _))
      | (rename_i hf; exact Or.inl ⟨fun he => hf (mirror_iff.mpr he), by tidy, by tidy⟩)
  refine Leads.then link fun w hw => ?_
  rcases hw with ⟨hn, hpw, h4⟩ | ⟨hc, hpw, hww, {", ".join(fact_names)}⟩
  · exact Leads.here ⟨fun hi => absurd hi.1.1 hn, fun _ => ⟨hpw, h4⟩⟩
  refine Leads.then (MC.Find.{self.image}.Read.read w (by rw [hww.1]; exact h.read) hpw) fun u hu => ?_
  by_cases hf : {self.read_fit("w")}
  swap
  · obtain ⟨hp, h4⟩ := hu.2 hf
    refine Leads.here ⟨fun hi => (hf ?_).elim, fun _ => ⟨hp, h4⟩⟩
    rw [{fit_rw}]; exact hi.1.2
  obtain ⟨{', '.join(f'j{n}' for n in sorted(read_wrote))}, rfl⟩ := hu.1 hf
  rw [{fit_rw}] at hf
  have hi : Intact s := ⟨hc, hf⟩
  have hwu : Wrote {regs(written)} s ({state}.jump (w.get 1#5 &&& ~~~1#32)) :=
    Wrote.then (ys := {regs(read_wrote)}) hww (by (repeat (with_reducible first | refine Wrote.jump ?_ _ | refine Wrote.set ?_ (by decide) _)); exact Wrote.none _ _) (by decide) (by decide)
  generalize hu0 : {state}.jump (w.get 1#5 &&& ~~~1#32) = u0 at hwu
  have hpu : u0.pc = {self.start:#x}#32 := by rw [← hu0, h1]; rfl
{kept_facts}
{val_facts}
  have hloaded : Loaded u0.mem entry code := by rw [hwu.1]; exact h.loaded
  have hcur := h.{picked}
  cases {picked} with
{cases_text}

#print axioms resumes

end {ns}
'''

    def read_fit(self, w):
        _, _, args, _, _ = self.calls[0]
        by_place = {place(t): n for n, t in args.items() if place(t)}
        return " ∧ ".join(f"{w}.get {by_place[q]}#5 = ~~~ {w}.get {by_place[p]}#5" for p, q in self.call_pairs)

    def binder(self, k):
        return self.match[k]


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


def control(module, text):
    yes = accepted(module + "Wrong", text)
    for left in (HERE / f"lean/{module}Wrong.lean", HERE / f"lean/{module}Wrong.refused"):
        left.unlink(missing_ok=True)
    return "refused" if not yes else "ACCEPTED"


def main():
    image, program, function, read_image = sys.argv[1:5]
    print("| Theorem | From, to | Said by Lean | The wrong statement |\n|---|---|---|---|")
    try:
        r = Reads(image, program, function, read_image)
        read_module = f"MC/Find/{image}/Resumed/Read"
        main_module = f"MC/Find/{image}/Resumed/{r.name}"
        read_text, main_text = r.read_text(), r.text()
    except ValueError as why:
        print(f"| `{function}` | | {why} | |")
        sys.exit(1)
    yes = accepted(read_module, read_text)
    wrong = control(read_module, r.read_text(wrong=True)) if yes else ""
    print(f"| `read`, at {r.calls[0][1]:#x} | to its return or the halt | {'proven' if yes else 'refused'} | {wrong} |", flush=True)
    failed = not yes or wrong == "ACCEPTED"
    if yes:
        yes = accepted(main_module, main_text)
        wrong = control(main_module, r.text(wrong=True)) if yes else ""
        print(f"| `{function}` from the reads | {r.first:#x} to {r.arms[0].on:#x} or the halt | "
              f"{'proven' if yes else 'refused'} | {wrong} |", flush=True)
        failed |= not yes or wrong == "ACCEPTED"
    sys.exit(failed)


if __name__ == "__main__":
    main()
