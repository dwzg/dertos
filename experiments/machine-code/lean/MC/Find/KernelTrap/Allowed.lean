import MC.Image.KernelTrap
import MC.Find.Loop

/-!
# The loop at 0x80005516 against `kernel.allowed_loop`

Written by `tools/find.py` for `crates/dertos-core/src/kernel.rs:445`: `found` in `a0`, the entries
through `a1`, `from` in `a6`, `to` in `a2`, `bits` in `a3`.

Registers: a0 a1 a6 a2 a3
-/

open MC MC.Image.KernelTrap
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.KernelTrap.Allowed


/-- One entry, seen from the register that the loop moves. -/
structure Entry (s : State) (p : Word) (t : Signal) : Prop where
  f0 : s.word (p) = t.bits.bv
  f1 : (s.word (p + 4294967288#32)).toNat = t.from.val
  f2 : (s.word (p + 4294967292#32)).toNat = t.to.val

theorem Entry.of_word {s u : State} {p q : Word} {t t' : Signal} (h : Entry s p t)
    (hw : ∀ a, u.word a = s.word a) (hm : u.mem = s.mem) (ep : q = p) (et : t' = t) : Entry u q t' := by
  subst ep et
  have e : u.word = s.word := funext hw
  exact ⟨by first | (rw [e]; exact h.f0) | (rw [hm]; exact h.f0), by first | (rw [e]; exact h.f1) | (rw [hm]; exact h.f1), by first | (rw [e]; exact h.f2) | (rw [hm]; exact h.f2)⟩

/-- In a state whose memory is the same on the bytes of the entry. -/
theorem Entry.kept {s u : State} {p q : Word} {t t' : Signal} (h : Entry s p t)
    (hk : MC.Find.Kept s u (p - 8#32) 12) (ep : q = p) (et : t' = t) : Entry u q t' := by
  rw [ep, et]
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · first | (simp (disch := first | bv_omega | fail) only [hk.word_at, hk.mem_at]; exact h0) | exact h0
  · first | (simp (disch := first | bv_omega | fail) only [hk.word_at, hk.mem_at]; exact h1) | exact h1
  · first | (simp (disch := first | bv_omega | fail) only [hk.word_at, hk.mem_at]; exact h2) | exact h2


/-- At the first instruction, with entries left. -/
structure Head (s0 : State) (signals : Slice Signal) («from» : Usize) («to» : Usize) (bits : U32) (x : Bool × Usize) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = 0x80005516#32
  wrote : Wrote [8#5, 9#5, 10#5, 11#5, 15#5] s0 s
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
def Out (s0 : State) (signals : Slice Signal) (x : Bool × Usize) (s : State) : Prop :=
  s.pc = 0x8000553c#32 ∧ Wrote [8#5, 9#5, 10#5, 11#5, 15#5] s0 s ∧ (s.get 10#5 = if x.1 then 1#32 else 0#32) ∧ x.2.val = signals.val.length

def R (s0 : State) (signals : Slice Signal) («from» : Usize) («to» : Usize) (bits : U32) (x : Bool × Usize) (s : State) : Prop :=
  Head s0 signals «from» «to» bits x s ∨ Out s0 signals x s

/-- Behind the loop: the result in the registers, and of the state `s0`
that the loop began in the memory and every register that the loop does
not write. -/
def Q (s0 : State) (r : Bool) (s : State) : Prop := s.pc = 0x8000553c#32 ∧ Wrote [8#5, 9#5, 10#5, 11#5, 15#5] s0 s ∧ (s.get 10#5 = if r then 1#32 else 0#32)

set_option hygiene false in
/-- The value that the model has now is the one in the registers. -/
local macro "value_holds" : tactic => `(tactic| first
  | (tidy; done)
  | (tidy; (first | (with_reducible assumption) | bv_omega | choices)))

set_option hygiene false in
/-- One round, for an entry of which what the model asks is known. -/
local macro "one_round" : tactic => `(tactic| (
  try casesm* _ ∧ _
  try simp only [hst, bind_ok, lift]
  repeat' first
    | simp only [bind_ok, bind_assoc_eq, Aeneas.Std.bind_assoc, lift, ↓reduceIte, eq_self, Bool.true_eq_false, Bool.false_eq_true]

    | split
    | (with_reducible refine Gen.Returns.bind (index_returns _ _) fun _ hb => ?_
       obtain ⟨hb, rfl⟩ := hb)
  all_goals (
    try simp only [bind_ok, lift]
    first
      | (refine Gen.Returns.bind (add_returns _ _) fun n2 hn2 => ?_
         try dsimp only
         try simp only [bind_ok, lift]
         refine Gen.Returns.bind (add_returns _ _) fun i2 hi2 => Gen.Returns.ok_iff.mpr ?_)
      | (refine Gen.Returns.bind (add_returns _ _) fun i2 hi2 => Gen.Returns.ok_iff.mpr ?_)
    show Leads _ (R s0 signals «from» «to» bits (_, i2))
    mstep
    walk_all 0x8000553c#32, 0x80005516#32
    all_goals (
      subst_vars
      try simp only [ones_or, BitVec.zero_or, UScalar.lt_equiv, Nat.not_lt, bne_iff_ne, ne_eq,
        Decidable.not_not, UScalar.eq_equiv_bv_eq] at *
      first
      | (exfalso; omega)
      | (have harr : s.get 11#5 + 12#32 = s.get 14#5 := by with_reducible assumption
         have one := Steps.one hrest (by omega) (by decide) harr
         clear harr
         refine Leads.here (Or.inr ⟨by tidy, by wrote, ?_, by scalar_tac⟩)
         value_holds)
      | (have harr : ¬s.get 11#5 + 12#32 = s.get 14#5 := by with_reducible assumption
         have ⟨rest, two⟩ := Steps.step hrest (by omega) harr
         clear harr
         refine Leads.here (Or.inl ⟨by is_loaded, by tidy, by wrote, ?_, ?_, ?_, ?_, ?_, by scalar_tac, ?_⟩)
         · value_holds
         · first | rfl | (tidy; done) | (tidy; with_reducible assumption) | exact ⟨_, rfl, by first | rfl | (tidy; done) | (tidy; with_reducible assumption)⟩ | (simp only [Given]; first | (tidy; done) | (tidy; with_reducible assumption) | (and_intros <;> first | (tidy; done) | (tidy; with_reducible assumption)))
         · first | rfl | (tidy; done) | (tidy; with_reducible assumption) | exact ⟨_, rfl, by first | rfl | (tidy; done) | (tidy; with_reducible assumption)⟩ | (simp only [Given]; first | (tidy; done) | (tidy; with_reducible assumption) | (and_intros <;> first | (tidy; done) | (tidy; with_reducible assumption)))
         · first | rfl | (tidy; done) | (tidy; with_reducible assumption) | exact ⟨_, rfl, by first | rfl | (tidy; done) | (tidy; with_reducible assumption)⟩ | (simp only [Given]; first | (tidy; done) | (tidy; with_reducible assumption) | (and_intros <;> first | (tidy; done) | (tidy; with_reducible assumption)))
         · exact Steps.of_eq rest (by tidy) (by tidy) (by simp only []; scalar_tac)
         · intro j hj
           simp only [] at hj
           exact (htable (j + 1) (by scalar_tac)).of_word (fun a => by tidy) (by first | rfl | tidy)
             (by tidy; bv_omega) (getElem_congr_idx (by scalar_tac)))))))


set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
theorem round (s0 : State) (signals : Slice Signal) («from» : Usize) («to» : Usize) (bits : U32) : ∀ x s, R s0 signals «from» «to» bits x s →
    Gen.Returns (kernel.allowed_loop.body signals «from» «to» bits x.1 x.2) (Goes (R s0 signals «from» «to» bits) (Q s0 ) s) := by
  rintro ⟨found, i⟩ s (h | ⟨hpc, hwrote, hl, hi⟩)
  · obtain ⟨hload, hpc, hwrote, hl, hr0, hr1, hr2, hrest, hmore, htable⟩ := h
    have he := htable 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero, BitVec.add_zero, ↓reduceIte] at he
    obtain ⟨hf0, hf1, hf2⟩ := he
    simp only at hl hrest hmore htable ⊢
    unfold kernel.allowed_loop.body
    simp only []
    split
    case isFalse hc => exact absurd (by scalar_tac) hc
    refine Gen.Returns.bind (index_returns _ _) fun entry ⟨_, he⟩ => ?_
    subst he
    first | (one_round) | fail "refused"
  · try simp only at hl hi ⊢
    unfold kernel.allowed_loop.body
    try simp only []
    split
    case isTrue hc => exact absurd hc (by scalar_tac)
    exact Gen.Returns.ok_iff.mpr (Leads.here ⟨hpc, hwrote, hl⟩)

/-- The loop: where the model's loop returns a value, the machine arrives
behind the loop with what this file says of that value in the registers,
and has written nothing else. -/
theorem loop (signals : Slice Signal) («from» : Usize) («to» : Usize) (bits : U32) (found : Bool) (i : Usize) (s0 s : State)
    (h : R s0 signals «from» «to» bits (found, i) s) :
    Gen.Returns (kernel.allowed_loop signals «from» «to» bits found i) fun r => Leads s (Q s0 r) :=
  loop_leads _ (R s0 signals «from» «to» bits) (Q s0 ) (fun ⟨a, b⟩ s h => round s0 signals «from» «to» bits (a, b) s h) (found, i) s h

#print axioms loop

end MC.Find.KernelTrap.Allowed
