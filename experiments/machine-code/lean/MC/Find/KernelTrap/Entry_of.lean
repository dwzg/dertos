import MC.Image.KernelTrap
import MC.Find.Loop

/-!
# The loop at 0x8000539c against `kernel.entry_of_loop`

Written by `tools/find.py` for `crates/dertos-core/src/kernel.rs:460`: `found` in `a0 and =line and a2 and a3`, the entries
through `a1`, `line` in `a6`.

Registers: a0 =line a2 a3 a1 a6
-/

open MC MC.Image.KernelTrap
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.KernelTrap.Entry_of

/-- What the registers keep of an entry that is there or not. -/
def Kept (s : State) (line : U32) : Option config.Interrupt → Prop
  | .none => s.get 10#5 = 0#32
  | .some e => s.get 10#5 = 1#32 ∧ e.line = line ∧ (s.get 12#5).toNat = e.owner.val ∧ s.get 13#5 = e.bits.bv

/-- One entry, seen from the register that the loop moves. -/
structure Entry (s : State) (p : Word) (t : Interrupt) : Prop where
  f0 : s.word (p + 4#32) = t.bits.bv
  f1 : s.word (p + 4294967292#32) = t.line.bv
  f2 : (s.word (p)).toNat = t.owner.val

theorem Entry.of_word {s u : State} {p q : Word} {t t' : Interrupt} (h : Entry s p t)
    (hw : ∀ a, u.word a = s.word a) (hm : u.mem = s.mem) (ep : q = p) (et : t' = t) : Entry u q t' := by
  subst ep et
  have e : u.word = s.word := funext hw
  exact ⟨by first | (rw [e]; exact h.f0) | (rw [hm]; exact h.f0), by first | (rw [e]; exact h.f1) | (rw [hm]; exact h.f1), by first | (rw [e]; exact h.f2) | (rw [hm]; exact h.f2)⟩

/-- In a state whose memory is the same on the bytes of the entry. -/
theorem Entry.kept {s u : State} {p q : Word} {t t' : Interrupt} (h : Entry s p t)
    (hk : MC.Find.Kept s u (p - 4#32) 12) (ep : q = p) (et : t' = t) : Entry u q t' := by
  rw [ep, et]
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · first | (simp (disch := first | bv_omega | fail) only [hk.word_at, hk.mem_at]; exact h0) | exact h0
  · first | (simp (disch := first | bv_omega | fail) only [hk.word_at, hk.mem_at]; exact h1) | exact h1
  · first | (simp (disch := first | bv_omega | fail) only [hk.word_at, hk.mem_at]; exact h2) | exact h2


/-- At the first instruction, with entries left. -/
structure Head (s0 : State) (interrupts : Slice Interrupt) (line : U32) (x : Option config.Interrupt × Usize) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = 0x8000539c#32
  wrote : Wrote [9#5, 10#5, 11#5, 12#5, 13#5, 15#5] s0 s
  value : Kept s line x.1
  r0 : s.get 16#5 = line.bv
  rest : Steps (s.get 11#5) (s.get 14#5) 12 (interrupts.val.length - x.2.val)
  more : x.2.val < interrupts.val.length
  table : ∀ j (h : x.2.val + j < interrupts.val.length),
    Entry s (s.get 11#5 + BitVec.ofNat 32 (12 * j)) interrupts.val[x.2.val + j]

/-- Behind the loop, with no entry left. The machine asks at the end of a
round whether one is left, the model at its beginning. -/
def Out (s0 : State) (interrupts : Slice Interrupt) (line : U32) (x : Option config.Interrupt × Usize) (s : State) : Prop :=
  s.pc = 0x800053be#32 ∧ Wrote [9#5, 10#5, 11#5, 12#5, 13#5, 15#5] s0 s ∧ (Kept s line x.1) ∧ x.2.val = interrupts.val.length

def R (s0 : State) (interrupts : Slice Interrupt) (line : U32) (x : Option config.Interrupt × Usize) (s : State) : Prop :=
  Head s0 interrupts line x s ∨ Out s0 interrupts line x s

/-- Behind the loop: the result in the registers, and of the state `s0`
that the loop began in the memory and every register that the loop does
not write. -/
def Q (s0 : State) (line : U32) (r : Option config.Interrupt) (s : State) : Prop := s.pc = 0x800053be#32 ∧ Wrote [9#5, 10#5, 11#5, 12#5, 13#5, 15#5] s0 s ∧ (Kept s line r)

set_option hygiene false in
/-- The value that the model has now is the one in the registers. -/
local macro "value_holds" : tactic => `(tactic| first
  | (tidy; done)
  | (tidy; (first | (with_reducible assumption) | bv_omega | choices))
  | (simp only [Kept]; (try simp only [hi0]); first | (tidy; done) | (and_intros <;> first | (tidy; done) | (tidy; first | (with_reducible assumption) | bv_omega | choices | scalar_tac)) | (exfalso; choices)))

set_option hygiene false in
/-- One round, for an entry of which what the model asks is known. -/
local macro "one_round" : tactic => `(tactic| (
  try simp only [Kept] at hl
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
    show Leads _ (R s0 interrupts line (_, i2))
    mstep
    walk_all 0x800053be#32, 0x8000539c#32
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
         refine Leads.here (Or.inl ⟨by is_loaded, by tidy, by wrote, ?_, ?_, ?_, by scalar_tac, ?_⟩)
         · value_holds
         · first | rfl | (tidy; done) | (tidy; with_reducible assumption) | exact ⟨_, rfl, by first | rfl | (tidy; done) | (tidy; with_reducible assumption)⟩ | (simp only [Given]; first | (tidy; done) | (tidy; with_reducible assumption) | (and_intros <;> first | (tidy; done) | (tidy; with_reducible assumption)))
         · exact Steps.of_eq rest (by tidy) (by tidy) (by simp only []; scalar_tac)
         · intro j hj
           simp only [] at hj
           exact (htable (j + 1) (by scalar_tac)).of_word (fun a => by tidy) (by first | rfl | tidy)
             (by tidy; bv_omega) (getElem_congr_idx (by scalar_tac)))))))


set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
theorem round (s0 : State) (interrupts : Slice Interrupt) (line : U32) : ∀ x s, R s0 interrupts line x s →
    Gen.Returns (kernel.entry_of_loop.body interrupts line x.1 x.2) (Goes (R s0 interrupts line) (Q s0 line) s) := by
  rintro ⟨found, i⟩ s (h | ⟨hpc, hwrote, hl, hi⟩)
  · obtain ⟨hload, hpc, hwrote, hl, hr0, hrest, hmore, htable⟩ := h
    have he := htable 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero, BitVec.add_zero, ↓reduceIte] at he
    obtain ⟨hf0, hf1, hf2⟩ := he
    simp only at hl hrest hmore htable ⊢
    unfold kernel.entry_of_loop.body
    simp only []
    split
    case isFalse hc => exact absurd (by scalar_tac) hc
    refine Gen.Returns.bind (index_returns _ _) fun entry ⟨_, he⟩ => ?_
    subst he
    first | (rcases found with _ | found <;> one_round) | fail "refused"
  · try simp only at hl hi ⊢
    unfold kernel.entry_of_loop.body
    try simp only []
    split
    case isTrue hc => exact absurd hc (by scalar_tac)
    exact Gen.Returns.ok_iff.mpr (Leads.here ⟨hpc, hwrote, hl⟩)

/-- The loop: where the model's loop returns a value, the machine arrives
behind the loop with what this file says of that value in the registers,
and has written nothing else. -/
theorem loop (interrupts : Slice Interrupt) (line : U32) (found : Option config.Interrupt) (i : Usize) (s0 s : State)
    (h : R s0 interrupts line (found, i) s) :
    Gen.Returns (kernel.entry_of_loop interrupts line found i) fun r => Leads s (Q s0 line r) :=
  loop_leads _ (R s0 interrupts line) (Q s0 line) (fun ⟨a, b⟩ s h => round s0 interrupts line (a, b) s h) (found, i) s h

#print axioms loop

end MC.Find.KernelTrap.Entry_of
