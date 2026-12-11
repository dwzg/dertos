import MC.Image.SelftestRest
import MC.Find.Loop

/-!
# The loop at 0x80007aa6 against `idle.deepest_loop`

Written by `tools/find.py` for `crates/dertos-core/src/idle.rs:47`: `depth` in `t2`, `wake` in `t3 and t6`, the entries
through `a5`, `bound` in `s1`, `spare` in `a7 and t1`.

Registers: t2 t3 t6 a5 s1 a7 t1
-/

open MC MC.Image.SelftestRest
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.SelftestRest.Deepest2


/-- One entry, seen from the register that the loop moves. -/
structure Entry (s : State) (p : Word) (t : SleepState) : Prop where
  f0 : wide (s.word (p)) (s.word (p + 4#32)) = t.wake.val

theorem Entry.of_word {s u : State} {p q : Word} {t t' : SleepState} (h : Entry s p t)
    (hw : ∀ a, u.word a = s.word a) (hm : u.mem = s.mem) (ep : q = p) (et : t' = t) : Entry u q t' := by
  subst ep et
  have e : u.word = s.word := funext hw
  exact ⟨by first | (rw [e]; exact h.f0) | (rw [hm]; exact h.f0)⟩

/-- In a state whose memory is the same on the bytes of the entry. -/
theorem Entry.kept {s u : State} {p q : Word} {t t' : SleepState} (h : Entry s p t)
    (hk : MC.Find.Kept s u p 8) (ep : q = p) (et : t' = t) : Entry u q t' := by
  rw [ep, et]
  obtain ⟨h0⟩ := h
  refine ⟨?_⟩
  · first | (simp (disch := first | bv_omega | fail) only [hk.word_at, hk.mem_at]; exact h0) | exact h0


/-- At the first instruction, with entries left. -/
structure Head (s0 : State) (sleeps : Slice SleepState) (bound : Usize) (spare : Option U64) (x : Usize × U64 × Usize) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = 0x80007aa6#32
  wrote : Wrote [7#5, 8#5, 11#5, 12#5, 13#5, 14#5, 15#5, 28#5, 31#5] s0 s
  value : (s.get 7#5).toNat = x.1.val ∧ wide (s.get 28#5) (s.get 31#5) = x.2.1.val
  r0 : (s.get 9#5).toNat = bound.val
  r1 : ∃ x, spare = some x ∧ wide (s.get 17#5) (s.get 6#5) = x.val
  cnt : (s.get 11#5).toNat = x.2.2.val
  len : (s.get 16#5).toNat = sleeps.val.length
  more : x.2.2.val < sleeps.val.length
  table : ∀ j (h : x.2.2.val + j < sleeps.val.length),
    Entry s (s.get 15#5 + BitVec.ofNat 32 (8 * j)) sleeps.val[x.2.2.val + j]

/-- Behind the loop, with no entry left. The machine asks at the end of a
round whether one is left, the model at its beginning. -/
def Out (s0 : State) (sleeps : Slice SleepState) (x : Usize × U64 × Usize) (s : State) : Prop :=
  s.pc = 0x80007ace#32 ∧ Wrote [7#5, 8#5, 11#5, 12#5, 13#5, 14#5, 15#5, 28#5, 31#5] s0 s ∧ ((s.get 7#5).toNat = x.1.val ∧ wide (s.get 28#5) (s.get 31#5) = x.2.1.val) ∧ x.2.2.val = sleeps.val.length

def R (s0 : State) (sleeps : Slice SleepState) (bound : Usize) (spare : Option U64) (x : Usize × U64 × Usize) (s : State) : Prop :=
  Head s0 sleeps bound spare x s ∨ Out s0 sleeps x s

/-- Behind the loop: the result in the registers, and of the state `s0`
that the loop began in the memory and every register that the loop does
not write. -/
def Q (s0 : State) (r : Usize × U64) (s : State) : Prop := s.pc = 0x80007ace#32 ∧ Wrote [7#5, 8#5, 11#5, 12#5, 13#5, 14#5, 15#5, 28#5, 31#5] s0 s ∧ ((s.get 7#5).toNat = r.1.val ∧ wide (s.get 28#5) (s.get 31#5) = r.2.val)

set_option hygiene false in
/-- The value that the model has now is the one in the registers. -/
local macro "value_holds" : tactic => `(tactic| first
  | (tidy; done)
  | (tidy; (first | (with_reducible assumption) | bv_omega | choices))
  | (and_intros <;> (first | (tidy; done) | (tidy; (first | (with_reducible assumption) | bv_omega | choices | scalar_tac))))
  | (exfalso; choices))

set_option hygiene false in
/-- One round, for an entry of which what the model asks is known. -/
local macro "one_round" : tactic => `(tactic| (
  try casesm* _ ∧ _
  try simp only [hst, bind_ok, lift, idle.in_time]
  repeat' first
    | simp only [bind_ok, bind_assoc_eq, Aeneas.Std.bind_assoc, lift, ↓reduceIte, eq_self, Bool.true_eq_false, Bool.false_eq_true, idle.in_time]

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
    show Leads _ (R s0 sleeps bound _ (_, _, i2))
    mstep
    walk_all 0x80007ace#32, 0x80007aa6#32
    all_goals (
      subst_vars
      try simp only [ones_or, BitVec.zero_or, UScalar.lt_equiv, Nat.not_lt, bne_iff_ne, ne_eq,
        Decidable.not_not, UScalar.eq_equiv_bv_eq] at *
      try simp only [one_usize] at *
      have hi1 : i2.val = i.val + 1 := by scalar_tac
      first
      | (exfalso; omega)
      | (exfalso; bv_omega)
      | (first | (have harr : s.get 16#5 = s.get 11#5 + 1#32 := by with_reducible assumption) | (have harr : s.get 11#5 + 1#32 = s.get 16#5 := by with_reducible assumption)
         refine Leads.here (Or.inr ⟨by tidy, by wrote, ?_, by first | bv_omega | scalar_tac⟩)
         value_holds)
      | (first | (have harr : ¬s.get 16#5 = s.get 11#5 + 1#32 := by with_reducible assumption) | (have harr : ¬s.get 11#5 + 1#32 = s.get 16#5 := by with_reducible assumption)
         refine Leads.here (Or.inl ⟨by is_loaded, by tidy, by wrote, ?_, ?_, ?_, ?_, ?_, by first | bv_omega | scalar_tac, ?_⟩)
         · value_holds
         · first | rfl | (tidy; done) | (tidy; with_reducible assumption) | exact ⟨_, rfl, by first | rfl | (tidy; done) | (tidy; with_reducible assumption)⟩ | (simp only [Given]; first | (tidy; done) | (tidy; with_reducible assumption) | (and_intros <;> first | (tidy; done) | (tidy; with_reducible assumption)))
         · first | rfl | (tidy; done) | (tidy; with_reducible assumption) | exact ⟨_, rfl, by first | rfl | (tidy; done) | (tidy; with_reducible assumption)⟩ | (simp only [Given]; first | (tidy; done) | (tidy; with_reducible assumption) | (and_intros <;> first | (tidy; done) | (tidy; with_reducible assumption)))
         · tidy; first | bv_omega | scalar_tac
         · first | (tidy; done) | (tidy; with_reducible assumption)
         · intro j hj
           simp only [] at hj
           exact (htable (j + 1) (by scalar_tac)).of_word (fun a => by tidy) (by first | rfl | tidy)
             (by tidy; bv_omega) (getElem_congr_idx (by scalar_tac)))))))


set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
theorem round (s0 : State) (sleeps : Slice SleepState) (bound : Usize) (spare : Option U64) : ∀ x s, R s0 sleeps bound spare x s →
    Gen.Returns (idle.deepest_loop.body sleeps bound spare x.1 x.2.1 x.2.2) (Goes (R s0 sleeps bound spare) (Q s0 ) s) := by
  rintro ⟨depth, wake, i⟩ s (h | ⟨hpc, hwrote, hl, hi⟩)
  · obtain ⟨hload, hpc, hwrote, hl, hr0, hr1, hcnt, hlen, hmore, htable⟩ := h
    have he := htable 0 (by omega)
    obtain ⟨_, rfl, hr1⟩ := hr1
    simp only [Nat.mul_zero, Nat.add_zero, BitVec.add_zero, ↓reduceIte] at he
    obtain ⟨hf0⟩ := he
    simp only at hl hcnt hlen hmore htable ⊢
    unfold idle.deepest_loop.body
    simp only []
    split
    case isFalse hc => exact absurd (by scalar_tac) hc
    refine Gen.Returns.bind (index_returns _ _) fun entry ⟨_, he⟩ => ?_
    subst he
    first | (one_round) | fail "refused"
  · try simp only at hl hi ⊢
    unfold idle.deepest_loop.body
    try simp only []
    split
    case isTrue hc => exact absurd hc (by scalar_tac)
    exact Gen.Returns.ok_iff.mpr (Leads.here ⟨hpc, hwrote, hl⟩)

/-- The loop: where the model's loop returns a value, the machine arrives
behind the loop with what this file says of that value in the registers,
and has written nothing else. -/
theorem loop (sleeps : Slice SleepState) (bound : Usize) (spare : Option U64) (depth : Usize) (wake : U64) (i : Usize) (s0 s : State)
    (h : R s0 sleeps bound spare (depth, wake, i) s) :
    Gen.Returns (idle.deepest_loop sleeps bound spare depth wake i) fun r => Leads s (Q s0 r) :=
  loop_leads _ (R s0 sleeps bound spare) (Q s0 ) (fun ⟨a, b⟩ s h => round s0 sleeps bound spare (a, b) s h) (depth, wake, i) s h

#print axioms loop

end MC.Find.SelftestRest.Deepest2
