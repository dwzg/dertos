#!/usr/bin/env python3
"""Finds, for a loop of the machine, the proof that it computes what the
model's loop computes, by trying every way to place the model's values.

    find.py [loop ...]

A loop is described below by what the other tools give: where it begins
and leaves (`outline.py`), the model's loop and its values (the file that
Aeneas made), the registers that the loop carries (`carried.py`), the
register that it moves through the entries and where that stops
(`loops.py`), and how an entry lies in memory, seen from that register
(the debug information's layout). What is not known is which carried
register holds which value. Every way is written out as a Lean file from
one template, with one proof script for all, and Lean says which one
holds. The file that passes is kept as `lean/MC/Find/<Name>.lean`.

Nothing in a description is believed: a wrong place, offset or form makes
a statement that Lean refuses, or one that nothing after it can use.
"""

import itertools
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).parent))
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

LOOPS = {
    # `idle::bound`, idle.rs:19: the least depth that a waiting task allows.
    "Bound": dict(
        head=0x800058de, leaves=0x8000590c, model="idle.bound_loop",
        slice=("tasks", "Task"), reads=[], value=("least", "Usize", "number"),
        carried=["a0", "a1"], stride=80, end="a2",
        entry=[(-44, "tag", "state"), (-40, "zero", None), (0, "number", "depth")],
        cases="state"),
    # `kernel::attentive`, kernel.rs:739: no waiting task has a notification.
    "Attentive": dict(
        head=0x80004ef8, leaves=0x80004f28, model="kernel.attentive_loop",
        slice=("tasks", "Task"), reads=[], value=("ok1", "Bool", "flag"),
        carried=["a0", "a1"], stride=80, end="a2",
        entry=[(-48, "tag", "state"), (-44, "zero", None), (0, "bits", "pending")],
        cases="state"),
    # `kernel::permitted`, kernel.rs:430: there is a channel between two tasks.
    "Permitted": dict(
        head=0x80004ec6, leaves=0x80004ede, model="kernel.permitted_loop",
        slice=("channels", "Channel"), reads=[("«from»", "Usize", "number", "a3"), ("«to»", "Usize", "number", "s0")],
        value=("found", "Bool", "flag"),
        carried=["a1", "s1"], stride=8, end="a2",
        entry=[(-4, "number", "«from»"), (0, "number", "«to»")],
        cases=None),
    # `idle::bound` again, where the compiler put it a second time.
    "BoundAgain": dict(
        head=0x80005972, leaves=0x800059a0, model="idle.bound_loop",
        slice=("tasks", "Task"), reads=[], value=("least", "Usize", "number"),
        carried=["a0", "a1"], stride=80, end="a2",
        entry=[(-44, "tag", "state"), (-40, "zero", None), (0, "number", "depth")],
        cases="state"),
    # `kernel::permitted` again, with other registers.
    "PermittedAgain": dict(
        head=0x80005586, leaves=0x800055a0, model="kernel.permitted_loop",
        slice=("channels", "Channel"), reads=[("«from»", "Usize", "number", "a6"), ("«to»", "Usize", "number", "a2")],
        value=("found", "Bool", "flag"),
        carried=["a1", "a3"], stride=8, end="a4",
        entry=[(-4, "number", "«from»"), (0, "number", "«to»")],
        cases=None),
    # `kernel::allowed`, kernel.rs:445: a signal lets a task set notifications.
    "Allowed": dict(
        head=0x80005516, leaves=0x8000553c, model="kernel.allowed_loop",
        slice=("signals", "Signal"),
        reads=[("«from»", "Usize", "number", "a6"), ("«to»", "Usize", "number", "a2"), ("bits", "U32", "bits", "a3")],
        value=("found", "Bool", "flag"),
        carried=["a0", "a1"], stride=12, end="a4",
        entry=[(-8, "number", "«from»"), (-4, "number", "«to»"), (0, "bits", "bits")],
        cases=None),
}


def r(name):
    return f"{REG.index(name)}#5"


def text(name, loop, value_in, moving):
    """The Lean file for one way to place the value and the moving register."""
    slice_, element = loop["slice"]
    value, kind, form = loop["value"]
    reads = loop["reads"]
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
        split = (f"    cases hst : {slice_}.val[i.val].{loop['cases']} with\n"
                 f"    | Receiving limit => cases limit <;> one_round\n"
                 f"    | _ => one_round")
    else:
        split = "    one_round"
    nl = "\n"
    return f"""import MC.Image.KernelTrap
import MC.Find.Loop
import MC.Proof.Layout

/-!
# The loop at {loop['head']:#x} against `{loop['model']}`

Written by `tools/find.py`: `{value}` in `{value_in}`, the entries through `{moving}`.
-/

open MC MC.Image.KernelTrap MC.Layout
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.{name}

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

end MC.Find.{name}
"""


def main():
    names = sys.argv[1:] or list(LOOPS)
    failed = False
    for name in names:
        loop = LOOPS[name]
        ways = list(itertools.permutations(loop["carried"], 2))
        module = f"MC/Find/{name}"

        def verdict(way):
            return trial.Trial(module, text(name, loop, *way)).verdict(module, 900)

        proven = []
        for way, said in zip(ways, trial.each(ways, verdict)):
            print(f"{name}: `{loop['value'][0]}` in {way[0]}, entries through {way[1]}: "
                  f"{'proven' if said else 'no end' if said is None else 'refused'}", flush=True)
            if said:
                proven.append(way)
        if len(proven) == 1:
            (HERE / f"lean/{module}.lean").write_text(text(name, loop, *proven[0]))
        else:
            failed = True
            print(f"{name}: {len(proven)} of {len(ways)} ways are proven")
    sys.exit(failed)


if __name__ == "__main__":
    main()
