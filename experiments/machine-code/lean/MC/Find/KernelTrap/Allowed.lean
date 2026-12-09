import MC.Image.KernelTrap
import MC.Find.Loop
import MC.Proof.Layout

/-!
# The loop at 0x80005516 against `kernel.allowed_loop`

Written by `tools/find.py` for `crates/dertos-core/src/kernel.rs:445`: `found` in `a0`, the entries
through `a1`, `from` in `a6`, `to` in `a2`, `bits` in `a3`.
-/

open MC MC.Image.KernelTrap MC.Layout
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.KernelTrap.Allowed

/-- One entry, seen from the register that the loop moves. -/
structure Entry (s : State) (p : Word) (t : Signal) : Prop where
  f0 : s.word p = t.bits.bv
  f1 : (s.word (p + 0xfffffff8#32)).toNat = t.from.val
  f2 : (s.word (p + 0xfffffffc#32)).toNat = t.to.val

theorem Entry.of_word {s u : State} {p q : Word} {t t' : Signal} (h : Entry s p t)
    (hw : ∀ a, u.word a = s.word a) (ep : q = p) (et : t' = t) : Entry u q t' := by
  subst ep et; exact ⟨by rw [hw, h.f0], by rw [hw, h.f1], by rw [hw, h.f2]⟩

/-- At the first instruction, with entries left. -/
structure Head (signals : Slice Signal) («from» : Usize) («to» : Usize) (bits : U32) (x : Bool × Usize) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = 0x80005516#32
  value : s.get 10#5 = if x.1 then 1#32 else 0#32
  r0 : (s.get 16#5).toNat = «from».val
  r1 : (s.get 12#5).toNat = «to».val
  r2 : s.get 13#5 = bits.bv
  rest : Steps (s.get 11#5) (s.get 14#5) 12 (signals.val.length - x.2.val)
  more : x.2.val < signals.val.length
  table : ∀ j (h : x.2.val + j < signals.val.length),
    Entry s (s.get 11#5 + BitVec.ofNat 32 (12 * j)) signals.val[x.2.val + j]

/-- Behind the loop, with no entry left. The machine asks at the end of a
round whether one is left, the model at its beginning. -/
def Out (signals : Slice Signal) (x : Bool × Usize) (s : State) : Prop :=
  s.pc = 0x8000553c#32 ∧ (s.get 10#5 = if x.1 then 1#32 else 0#32) ∧ x.2.val = signals.val.length

def R (signals : Slice Signal) («from» : Usize) («to» : Usize) (bits : U32) (x : Bool × Usize) (s : State) : Prop :=
  Head signals «from» «to» bits x s ∨ Out signals x s

def Q (r : Bool) (s : State) : Prop := s.pc = 0x8000553c#32 ∧ (s.get 10#5 = if r then 1#32 else 0#32)

set_option hygiene false in
/-- One round, for an entry of which what the model asks is known. -/
local macro "one_round" : tactic => `(tactic| (
  try simp only [hst, bind_ok, lift]
  repeat' first | split | simp only [bind_ok, lift]
  all_goals (
    try simp only [bind_ok, lift]
    refine Gen.Returns.bind (add_returns _ _) fun i2 hi2 => Gen.Returns.ok_iff.mpr ?_
    show Leads s (R signals «from» «to» bits (_, i2))
    mstep
    walk_all 0x8000553c#32, 0x80005516#32
    all_goals (
      subst_vars
      try simp only [ones_or, BitVec.zero_or, UScalar.lt_equiv, Nat.not_lt, bne_iff_ne, ne_eq,
        Decidable.not_not, UScalar.eq_equiv_bv_eq] at *
      first
      | (have harr : s.get 11#5 + 12#32 = s.get 14#5 := by assumption
         have one := Steps.one hrest (by omega) (by decide) harr
         clear harr
         refine Leads.here (Or.inr ⟨by tidy, ?_, by scalar_tac⟩)
         first | (tidy; done) | (tidy; first | assumption | bv_omega | choices))
      | (have harr : ¬s.get 11#5 + 12#32 = s.get 14#5 := by assumption
         have ⟨rest, two⟩ := Steps.step hrest (by omega) harr
         clear harr
         refine Leads.here (Or.inl ⟨by is_loaded, by tidy, ?_, ?_, ?_, ?_, ?_, by scalar_tac, ?_⟩)
         · first | (tidy; done) | (tidy; first | assumption | bv_omega | choices)
         · first | (tidy; done) | (tidy; assumption)
         · first | (tidy; done) | (tidy; assumption)
         · first | (tidy; done) | (tidy; assumption)
         · exact Steps.of_eq rest (by tidy) (by tidy) (by simp only []; scalar_tac)
         · intro j hj
           simp only [] at hj
           exact (htable (j + 1) (by scalar_tac)).of_word (fun a => by tidy)
             (by tidy; bv_omega) (getElem_congr_idx (by scalar_tac)))))))

set_option maxHeartbeats 3200000 in
theorem round (signals : Slice Signal) («from» : Usize) («to» : Usize) (bits : U32) : ∀ x s, R signals «from» «to» bits x s →
    Gen.Returns (kernel.allowed_loop.body signals «from» «to» bits x.1 x.2) (Goes (R signals «from» «to» bits) Q s) := by
  rintro ⟨found, i⟩ s (h | ⟨hpc, hl, hi⟩)
  · obtain ⟨hload, hpc, hl, hr0, hr1, hr2, hrest, hmore, htable⟩ := h
    have he := htable 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero, BitVec.add_zero] at he
    obtain ⟨hf0, hf1, hf2⟩ := he
    simp only at hl hrest hmore htable ⊢
    unfold kernel.allowed_loop.body
    simp only []
    split
    case isFalse hc => exact absurd (by scalar_tac) hc
    refine Gen.Returns.bind (index_returns _ _) fun entry ⟨_, he⟩ => ?_
    subst he
    one_round
  · try simp only at hl hi ⊢
    unfold kernel.allowed_loop.body
    try simp only []
    split
    case isTrue hc => exact absurd hc (by scalar_tac)
    exact Gen.Returns.ok_iff.mpr (Leads.here ⟨hpc, hl⟩)

/-- The loop: where the model's loop returns a value, the machine arrives
behind the loop with that value in `a0`. -/
theorem loop (signals : Slice Signal) («from» : Usize) («to» : Usize) (bits : U32) (found : Bool) (i : Usize) (s : State)
    (h : R signals «from» «to» bits (found, i) s) :
    Gen.Returns (kernel.allowed_loop signals «from» «to» bits found i) fun r => Leads s (Q r) :=
  loop_leads _ (R signals «from» «to» bits) Q (fun ⟨a, b⟩ s h => round signals «from» «to» bits (a, b) s h) (found, i) s h

#print axioms loop

end MC.Find.KernelTrap.Allowed
