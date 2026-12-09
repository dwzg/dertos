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
- where the loop begins and leaves, the register that it moves through
  the entries, by how much and up to which register, the registers that
  it carries and those that it only reads: from the instructions;
- the size of an entry and the places of its fields: from the debug
  information; and from what the loop loads, where the moving register
  points inside an entry.

What is left open is which carried register holds the model's value and
which one moves, and which register holds which of the values that the
model only reads. Every way is written out as a Lean file from one
template, with one proof script for all, and Lean says which one holds.
The file that passes is kept as `lean/MC/Find/<Image>/<Name>.lean`. A loop
that is not of the template's shape is listed with the reason.

Nothing in a description is believed: a wrong place, offset or form makes
a statement that Lean refuses, or one that nothing after it can use.
"""

import itertools
import json
import pathlib
import re
import sys

sys.path.insert(0, str(pathlib.Path(__file__).parent))
import carried
import hints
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
    "tag": lambda w, v: f"{w} = tag {v}",
    "zero": lambda w, v: f"{w} = 0#32",
}

# The file that Aeneas made of the proven core.
MODEL = HERE.parent.parent / "proofs/DeRTOS/Extracted/DertosCore.lean"
# How a value of a type of the model is in a word.
HELD = {"Std.Usize": "number", "Std.U32": "bits", "Bool": "flag"}
# A type of the model whose values are told apart by a number in memory:
# the field of eight bytes that holds it, and how a proof takes its cases.
# `MC.Layout.tag` says which number is which case.
TOLD = {"task.TaskState": "    | Receiving limit => cases limit <;> one_round\n    | _ => one_round"}
MOST = 24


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
    model = MODEL.read_text()
    _, code = outline.function(program, symbol)
    succ = outline.flow(code)
    loops = outline.loops(code[0][0], succ)
    before, uses = carried.live(code, succ)
    at = {a: (op, args) for a, op, args in code}
    after = {a: b for (a, _, _), (b, _, _) in zip(code, code[1:])}
    dies = None
    found, names = {}, {}
    for row in rows:
        if row["kind"] != "core":
            continue
        head, loop = row["head"], loops[row["head"]]
        body = sorted(loop["body"])
        path = row["function"].removeprefix("dertos_core::").replace("::", ".") + "_loop"
        short = path.split(".")[-1].removesuffix("_loop").capitalize()
        names[short] = names.get(short, 0) + 1
        name = short + ("" if names[short] == 1 else str(names[short]))

        def no(why):
            found[name] = (head, row["source"], why)

        m = re.search(rf"^def {re.escape(path)}\.body\n((?:  \(.*\n)+)  Result \(ControlFlow \((\S+) × Std\.Usize\) (\S+)\)\n((?:.*\n)+?)\n", model, re.M)
        if not m:
            no("the model has no loop of this function with one value and a counter")
            continue
        arguments = re.findall(r"\((\S+) : ([^()]+)\)", m.group(1))
        slices = [(v, ty.removeprefix("Slice ")) for v, ty in arguments if ty.startswith("Slice ")]
        if len(slices) != 1 or arguments[0][0] != slices[0][0] or arguments[-1] != ("i", "Std.Usize") or len(arguments) < 3:
            no("the model's loop is not over one slice with a counter")
            continue
        (slice_, element), (value, kind), reads = slices[0], arguments[-2], arguments[1:-2]
        if kind != m.group(2) or kind != m.group(3) or any(ty not in HELD for _, ty in reads + [(value, kind)]):
            no("a value of the model is of a type without a form in a word")
            continue
        # The machine: one way round, by a `bne` of a register that one
        # `addi` moves and one that the loop does not write.
        writes = {}
        for a in body:
            for reg in uses[a][1]:
                writes.setdefault(reg, []).append(a)
        if any(carried.call(*at[a]) or at[a][0] in outline.STORE for a in body):
            no("the loop calls or stores")
            continue
        op, args = at[loop["round"][0]]
        pair = args.split(",")[:2]
        moving = [(x, y) for x, y in (pair, pair[::-1]) if y not in writes and len(writes.get(x, [])) == 1
                  and at[writes[x][0]][0] == "addi" and at[writes[x][0]][1].split(",")[-2] == x]
        if len(loop["round"]) != 1 or op != "bne" or len(moving) != 1:
            no("the loop does not go round by one register that moves to an end")
            continue
        (moved, end), = moving
        stride = int(at[writes[moved][0]][1].split(",")[-1], 0)
        # An entry: the fields that the model reads of it, where the
        # debug information puts them, and from where the loop loads.
        variable = re.search(rf"let (\S+) ← Slice\.index_usize {re.escape(slice_)} i\n", m.group(4))
        fields = sorted(set(re.findall(rf"\b{re.escape(variable.group(1))}\.(«?\w+»?)", m.group(4)))) if variable else []
        types = {bare(f): ty for f, ty in (record(model, element) or {}).items()}
        if not fields or any(types.get(f) not in HELD and types.get(f) not in TOLD for f in fields):
            no("the model reads a field of a type without a form in memory")
            continue
        dies = dies or hints.dies(program)
        laid = layout(dies, element.split(".")[-1], fields)
        if not laid or laid[0] != stride:
            no("the entries are not of the size by which the register moves")
            continue
        words, told = [], None
        for f in fields:
            if types[f] in TOLD:
                words += [(laid[1][f], "tag", f), (laid[1][f] + 4, "zero", None)]
                told = f
            else:
                words.append((laid[1][f], HELD[types[f]], f))
        loads = {int(g.group(1), 0) for a in body if at[a][0] == "lw" and (g := re.search(rf",(-?\w+)\({moved}\)", at[a][1]))}
        shifts = [d for d in range(stride) if {w - d for w, _, _ in words} == loads]
        if len(shifts) != 1:
            no("what the loop loads is not the fields that the model reads")
            continue
        entry = [(w - shifts[0], how, f) for w, how, f in words]
        # Which carried register holds the value and which one moves is
        # for Lean to say, and which of the registers that the loop only
        # reads holds which of the values that the model only reads.
        kept = sorted(reg for reg in before[head] if reg in writes)
        inputs = sorted({reg for a in body for reg in uses[a][0]} - set(writes) - {end, "sp"})
        ways = [pair + rs for pair in itertools.permutations(kept, 2) for rs in itertools.permutations(inputs, len(reads))]
        if not ways or len(ways) > MOST:
            no(f"{len(ways)} ways to place the values")
            continue
        found[name] = dict(
            head=head, leaves=after[loop["round"][0]], source=row["source"], model=path, slice=(slice_, element.split(".")[-1]),
            reads=[(v, ty.removeprefix("Std."), HELD[ty]) for v, ty in reads],
            value=(value, kind.removeprefix("Std."), HELD[kind]), stride=stride, end=end, entry=entry,
            told=told, cases=TOLD[types[told]] if told else None, ways=ways)
    return found


def r(name):
    return f"{REG.index(name)}#5"


def text(image, name, loop, value_in, moving, *read_in):
    """The Lean file for one way to place the model's values."""
    slice_, element = loop["slice"]
    value, kind, form = loop["value"]
    reads = [read + (reg,) for read, reg in zip(loop["reads"], read_in)]
    p, end, stride = f"s.get {r(moving)}", f"s.get {r(loop['end'])}", loop["stride"]
    head, leaves = f"{loop['head']:#x}#32", f"{loop['leaves']:#x}#32"
    held = lambda v: FORM[form](f"s.get {r(value_in)}", v)
    fields = []
    for n, (offset, how, field) in enumerate(loop["entry"]):
        at = "p" if offset == 0 else f"p + {offset % 2**32:#x}#32"
        fields.append((f"f{n}", FORM[how](f"s.word ({at})" if offset else "s.word p", f"t.{field}")))
    read_fields = [(f"r{n}", FORM[how](f"s.get {r(reg)}", v)) for n, (v, _, how, reg) in enumerate(reads)]
    read_args = " ".join(f"({v} : {ty})" for v, ty, _, _ in reads)
    read_names = " ".join(v for v, _, _, _ in reads)
    tag_fields = " ".join(f"hf{n}" for n, (_, how, _) in enumerate(loop["entry"]) if how == "tag")
    known = f"\n  try simp only [hst, tag] at {tag_fields}" if loop["cases"] else ""
    keep_reads = "".join("\n         · first | (tidy; done) | (tidy; assumption)" for _ in reads)
    holes = ", ".join(["?_"] * (1 + len(reads)))
    if loop["cases"]:
        split = f"    cases hst : {slice_}.val[i.val].{loop['told']} with\n{loop['cases']}"
    else:
        split = "    one_round"
    nl = "\n"
    return f"""import MC.Image.{image}
import MC.Find.Loop
import MC.Proof.Layout

/-!
# The loop at {loop['head']:#x} against `{loop['model']}`

Written by `tools/find.py` for `{loop['source']}`: `{value}` in `{value_in}`, the entries
through `{moving}`{''.join(f', `{bare(v)}` in `{reg}`' for v, _, _, reg in reads)}.
-/

open MC MC.Image.{image} MC.Layout
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.{image}.{name}

/-- One entry, seen from the register that the loop moves. -/
structure Entry (s : State) (p : Word) (t : {element}) : Prop where
{nl.join(f"  {f} : {what}" for f, what in fields)}

theorem Entry.of_word {{s u : State}} {{p q : Word}} {{t t' : {element}}} (h : Entry s p t)
    (hw : ∀ a, u.word a = s.word a) (ep : q = p) (et : t' = t) : Entry u q t' := by
  subst ep et; exact ⟨{", ".join(f"by rw [hw, h.{f}]" for f, _ in fields)}⟩

/-- At the first instruction, with entries left. -/
structure Head ({slice_} : Slice {element}) {read_args} (x : {kind} × Usize) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = {head}
  value : {held("x.1")}
{"".join(f"  {f} : {what}{nl}" for f, what in read_fields)}  rest : Steps ({p}) ({end}) {stride} ({slice_}.val.length - x.2.val)
  more : x.2.val < {slice_}.val.length
  table : ∀ j (h : x.2.val + j < {slice_}.val.length),
    Entry s ({p} + BitVec.ofNat 32 ({stride} * j)) {slice_}.val[x.2.val + j]

/-- Behind the loop, with no entry left. The machine asks at the end of a
round whether one is left, the model at its beginning. -/
def Out ({slice_} : Slice {element}) (x : {kind} × Usize) (s : State) : Prop :=
  s.pc = {leaves} ∧ ({held("x.1")}) ∧ x.2.val = {slice_}.val.length

def R ({slice_} : Slice {element}) {read_args} (x : {kind} × Usize) (s : State) : Prop :=
  Head {slice_} {read_names} x s ∨ Out {slice_} x s

def Q (r : {kind}) (s : State) : Prop := s.pc = {leaves} ∧ ({held("r")})

set_option hygiene false in
/-- One round, for an entry of which what the model asks is known. -/
local macro "one_round" : tactic => `(tactic| ({known}
  try simp only [hst, bind_ok, lift]
  repeat' first | split | simp only [bind_ok, lift]
  all_goals (
    try simp only [bind_ok, lift]
    refine Gen.Returns.bind (add_returns _ _) fun i2 hi2 => Gen.Returns.ok_iff.mpr ?_
    show Leads s (R {slice_} {read_names} (_, i2))
    mstep
    walk_all {leaves}, {head}
    all_goals (
      subst_vars
      try simp only [ones_or, BitVec.zero_or, UScalar.lt_equiv, Nat.not_lt, bne_iff_ne, ne_eq,
        Decidable.not_not, UScalar.eq_equiv_bv_eq] at *
      first
      | (have harr : {p} + {stride}#32 = {end} := by assumption
         have one := Steps.one hrest (by omega) (by decide) harr
         clear harr
         refine Leads.here (Or.inr ⟨by tidy, ?_, by scalar_tac⟩)
         first | (tidy; done) | (tidy; first | assumption | bv_omega | choices))
      | (have harr : ¬{p} + {stride}#32 = {end} := by assumption
         have ⟨rest, two⟩ := Steps.step hrest (by omega) harr
         clear harr
         refine Leads.here (Or.inl ⟨by is_loaded, by tidy, {holes}, ?_, by scalar_tac, ?_⟩)
         · first | (tidy; done) | (tidy; first | assumption | bv_omega | choices){keep_reads}
         · exact Steps.of_eq rest (by tidy) (by tidy) (by simp only []; scalar_tac)
         · intro j hj
           simp only [] at hj
           exact (htable (j + 1) (by scalar_tac)).of_word (fun a => by tidy)
             (by tidy; bv_omega) (getElem_congr_idx (by scalar_tac)))))))

set_option maxHeartbeats 3200000 in
theorem round ({slice_} : Slice {element}) {read_args} : ∀ x s, R {slice_} {read_names} x s →
    Gen.Returns ({loop['model']}.body {slice_} {read_names} x.1 x.2) (Goes (R {slice_} {read_names}) Q s) := by
  rintro ⟨{value}, i⟩ s (h | ⟨hpc, hl, hi⟩)
  · obtain ⟨hload, hpc, hl, {"".join(f"hr{n}, " for n in range(len(reads)))}hrest, hmore, htable⟩ := h
    have he := htable 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero, BitVec.add_zero] at he
    obtain ⟨{", ".join(f"hf{n}" for n in range(len(fields)))}⟩ := he
    simp only at hl hrest hmore htable ⊢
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
    exact Gen.Returns.ok_iff.mpr (Leads.here ⟨hpc, hl⟩)

/-- The loop: where the model's loop returns a value, the machine arrives
behind the loop with that value in `{value_in}`. -/
theorem loop ({slice_} : Slice {element}) {read_args} ({value} : {kind}) (i : Usize) (s : State)
    (h : R {slice_} {read_names} ({value}, i) s) :
    Gen.Returns ({loop['model']} {slice_} {read_names} {value} i) fun r => Leads s (Q r) :=
  loop_leads _ (R {slice_} {read_names}) Q (fun ⟨a, b⟩ s h => round {slice_} {read_names} (a, b) s h) ({value}, i) s h

#print axioms loop

end MC.Find.{image}.{name}
"""


def main():
    image, program, table = sys.argv[1:4]
    only = sys.argv[4:]
    rows = json.loads(pathlib.Path(table).read_text())
    loops = describe(program, "dertos_trap", rows)
    failed, lines = False, []
    for name, loop in loops.items():
        if only and name not in only:
            continue
        if isinstance(loop, tuple):
            head, source, why = loop
            lines.append(f"| {head:#x} | `{source}` | | | | {why} |")
            continue
        module = f"MC/Find/{image}/{name}"

        def verdict(way):
            return trial.Trial(module, text(image, name, loop, *way)).verdict(module, 900)

        said = list(trial.each(loop["ways"], verdict))
        proven = [way for way, yes in zip(loop["ways"], said) if yes]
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
    print("\n".join(lines))
    sys.exit(failed)


if __name__ == "__main__":
    main()
