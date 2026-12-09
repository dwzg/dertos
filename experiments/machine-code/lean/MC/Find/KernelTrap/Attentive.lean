import MC.Image.KernelTrap
import MC.Find.Loop
import MC.Proof.Layout

/-!
# The loop at 0x80004ef8 against `kernel.attentive_loop`

Written by `tools/find.py` for `crates/dertos-core/src/kernel.rs:739`: `ok1` in `a0`, the entries
through `a1`.
-/

open MC MC.Image.KernelTrap MC.Layout
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.KernelTrap.Attentive

/-- One entry, seen from the register that the loop moves. -/
structure Entry (s : State) (p : Word) (t : Task) : Prop where
  f0 : s.word p = t.pending.bv
  f1 : s.word (p + 0xffffffd0#32) = tag t.state
  f2 : s.word (p + 0xffffffd4#32) = 0#32

theorem Entry.of_word {s u : State} {p q : Word} {t t' : Task} (h : Entry s p t)
    (hw : ∀ a, u.word a = s.word a) (ep : q = p) (et : t' = t) : Entry u q t' := by
  subst ep et; exact ⟨by rw [hw, h.f0], by rw [hw, h.f1], by rw [hw, h.f2]⟩

/-- At the first instruction, with entries left. -/
structure Head (tasks : Slice Task)  (x : Bool × Usize) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = 0x80004ef8#32
  value : s.get 10#5 = if x.1 then 1#32 else 0#32
  rest : Steps (s.get 11#5) (s.get 12#5) 80 (tasks.val.length - x.2.val)
  more : x.2.val < tasks.val.length
  table : ∀ j (h : x.2.val + j < tasks.val.length),
    Entry s (s.get 11#5 + BitVec.ofNat 32 (80 * j)) tasks.val[x.2.val + j]

/-- Behind the loop, with no entry left. The machine asks at the end of a
round whether one is left, the model at its beginning. -/
def Out (tasks : Slice Task) (x : Bool × Usize) (s : State) : Prop :=
  s.pc = 0x80004f28#32 ∧ (s.get 10#5 = if x.1 then 1#32 else 0#32) ∧ x.2.val = tasks.val.length

def R (tasks : Slice Task)  (x : Bool × Usize) (s : State) : Prop :=
  Head tasks  x s ∨ Out tasks x s

def Q (r : Bool) (s : State) : Prop := s.pc = 0x80004f28#32 ∧ (s.get 10#5 = if r then 1#32 else 0#32)

set_option hygiene false in
/-- One round, for an entry of which what the model asks is known. -/
local macro "one_round" : tactic => `(tactic| (
  try simp only [hst, tag] at hf1
  try simp only [hst, bind_ok, lift]
  repeat' first | split | simp only [bind_ok, lift]
  all_goals (
    try simp only [bind_ok, lift]
    refine Gen.Returns.bind (add_returns _ _) fun i2 hi2 => Gen.Returns.ok_iff.mpr ?_
    show Leads s (R tasks  (_, i2))
    mstep
    walk_all 0x80004f28#32, 0x80004ef8#32
    all_goals (
      subst_vars
      try simp only [ones_or, BitVec.zero_or, UScalar.lt_equiv, Nat.not_lt, bne_iff_ne, ne_eq,
        Decidable.not_not, UScalar.eq_equiv_bv_eq] at *
      first
      | (have harr : s.get 11#5 + 80#32 = s.get 12#5 := by assumption
         have one := Steps.one hrest (by omega) (by decide) harr
         clear harr
         refine Leads.here (Or.inr ⟨by tidy, ?_, by scalar_tac⟩)
         first | (tidy; done) | (tidy; first | assumption | bv_omega | choices))
      | (have harr : ¬s.get 11#5 + 80#32 = s.get 12#5 := by assumption
         have ⟨rest, two⟩ := Steps.step hrest (by omega) harr
         clear harr
         refine Leads.here (Or.inl ⟨by is_loaded, by tidy, ?_, ?_, by scalar_tac, ?_⟩)
         · first | (tidy; done) | (tidy; first | assumption | bv_omega | choices)
         · exact Steps.of_eq rest (by tidy) (by tidy) (by simp only []; scalar_tac)
         · intro j hj
           simp only [] at hj
           exact (htable (j + 1) (by scalar_tac)).of_word (fun a => by tidy)
             (by tidy; bv_omega) (getElem_congr_idx (by scalar_tac)))))))

set_option maxHeartbeats 3200000 in
theorem round (tasks : Slice Task)  : ∀ x s, R tasks  x s →
    Gen.Returns (kernel.attentive_loop.body tasks  x.1 x.2) (Goes (R tasks ) Q s) := by
  rintro ⟨ok1, i⟩ s (h | ⟨hpc, hl, hi⟩)
  · obtain ⟨hload, hpc, hl, hrest, hmore, htable⟩ := h
    have he := htable 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero, BitVec.add_zero] at he
    obtain ⟨hf0, hf1, hf2⟩ := he
    simp only at hl hrest hmore htable ⊢
    unfold kernel.attentive_loop.body
    simp only []
    split
    case isFalse hc => exact absurd (by scalar_tac) hc
    refine Gen.Returns.bind (index_returns _ _) fun entry ⟨_, he⟩ => ?_
    subst he
    cases hst : tasks.val[i.val].state with
    | Receiving limit => cases limit <;> one_round
    | _ => one_round
  · try simp only at hl hi ⊢
    unfold kernel.attentive_loop.body
    try simp only []
    split
    case isTrue hc => exact absurd hc (by scalar_tac)
    exact Gen.Returns.ok_iff.mpr (Leads.here ⟨hpc, hl⟩)

/-- The loop: where the model's loop returns a value, the machine arrives
behind the loop with that value in `a0`. -/
theorem loop (tasks : Slice Task)  (ok1 : Bool) (i : Usize) (s : State)
    (h : R tasks  (ok1, i) s) :
    Gen.Returns (kernel.attentive_loop tasks  ok1 i) fun r => Leads s (Q r) :=
  loop_leads _ (R tasks ) Q (fun ⟨a, b⟩ s h => round tasks  (a, b) s h) (ok1, i) s h

#print axioms loop

end MC.Find.KernelTrap.Attentive
