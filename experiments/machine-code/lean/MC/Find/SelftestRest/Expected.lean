import MC.Image.SelftestRest
import MC.Find.Loop

/-!
# The loop at 0x800079b4 against `idle.expected_loop`

Written by `tools/find.py` for `crates/dertos-core/src/idle.rs:72`: `found` in `a5`, the entries
through `a3`.

Registers: a5 a3
-/

open MC MC.Image.SelftestRest
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.SelftestRest.Expected

/-- How `state` of an entry lies in memory, seen from the register that the loop
moves, by what the debug information says. -/
def Told2 (w : Word → Word) (p : Word) : task.TaskState → Prop
  | .Runnable => w (p + 24#32) = 2#32 ∧ w (p + 28#32) = 0#32
  | .Sleeping x1 => w (p + 24#32) = 3#32 ∧ w (p + 28#32) = 0#32 ∧ wide (w (p + 32#32)) (w (p + 36#32)) = x1.val
  | .Faulted => w (p + 24#32) = 4#32 ∧ w (p + 28#32) = 0#32
  | .Receiving .none => w (p + 24#32) = 0#32 ∧ w (p + 28#32) = 0#32
  | .Receiving (.some x2) => w (p + 24#32) = 1#32 ∧ w (p + 28#32) = 0#32 ∧ wide (w (p + 32#32)) (w (p + 36#32)) = x2.val
  | .Sending x3 => w (p + 24#32) = 6#32 ∧ w (p + 28#32) = 0#32 ∧ (w (p + 32#32)).toNat = x3.val
  | .Awaiting x4 => w (p + 24#32) = 7#32 ∧ w (p + 28#32) = 0#32 ∧ (w (p + 32#32)).toNat = x4.val

/-- One entry, seen from the register that the loop moves. -/
structure Entry (s : State) (p : Word) (t : Interrupt) : Prop where
  f0 : (s.word (p)).toNat = t.owner.val

theorem Entry.of_word {s u : State} {p q : Word} {t t' : Interrupt} (h : Entry s p t)
    (hw : ∀ a, u.word a = s.word a) (hm : u.mem = s.mem) (ep : q = p) (et : t' = t) : Entry u q t' := by
  subst ep et
  have e : u.word = s.word := funext hw
  exact ⟨by first | (rw [e]; exact h.f0) | (rw [hm]; exact h.f0)⟩

/-- In a state whose memory is the same on the bytes of the entry. -/
theorem Entry.kept {s u : State} {p q : Word} {t t' : Interrupt} (h : Entry s p t)
    (hk : MC.Find.Kept s u (p - 4#32) 12) (ep : q = p) (et : t' = t) : Entry u q t' := by
  rw [ep, et]
  obtain ⟨h0⟩ := h
  refine ⟨?_⟩
  · first | (simp (disch := first | bv_omega | fail) only [hk.word_at, hk.mem_at]; exact h0) | exact h0

/-- One row of the table that the model reads at a place that an entry names. -/
structure Row (s : State) (p : Word) (t : Task) : Prop where
  f0 : Told2 s.word p t.state

theorem Row.of_word {s u : State} {p q : Word} {t t' : Task} (h : Row s p t)
    (hw : ∀ a, u.word a = s.word a) (hm : u.mem = s.mem) (ep : q = p) (et : t' = t) : Row u q t' := by
  subst ep et
  have e : u.word = s.word := funext hw
  exact ⟨by first | (rw [e]; exact h.f0) | (rw [hm]; exact h.f0)⟩

/-- In a state whose memory is the same on the bytes of the row. -/
theorem Row.kept {s u : State} {p q : Word} {t t' : Task} (h : Row s p t)
    (hk : MC.Find.Kept s u p 80) (ep : q = p) (et : t' = t) : Row u q t' := by
  rw [ep, et]
  obtain ⟨h0⟩ := h
  refine ⟨?_⟩
  · rcases hst : t.state with _ | x1 | _ | (_ | x2) | x3 | x4 <;> simp only [hst, Told2] at h0 ⊢ <;>
      first | (simp (disch := first | bv_omega | fail) only [hk.word_at, hk.mem_at]; exact h0) | exact h0

theorem Row.told {s : State} {p : Word} {t : Task} (h : Row s p t) :
    ∃ x, t.state = x ∧ Told2 s.word p x := ⟨_, rfl, h.f0⟩

/-- The place of a row, as the code makes it from the number it loaded. -/
theorem row_place (b w : Word) (n : Nat) (h : w.toNat = n) :
    b + BitVec.ofNat 32 (80 * n) = (w <<< 6) + ((w <<< 4)) + b := by
  subst h; bv_omega

/-- At the first instruction, with entries left. -/
structure Head (s0 : State) (interrupts : Slice Interrupt) (tasks : Slice task.Task) (x : Bool × Usize) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = 0x800079b4#32
  wrote : Wrote [8#5, 9#5, 13#5, 15#5] s0 s
  value : s.get 15#5 = if x.1 then 1#32 else 0#32
  rest : Steps (s.get 13#5) (s.get 14#5) 12 (interrupts.val.length - x.2.val)
  more : x.2.val < interrupts.val.length
  table : ∀ j (h : x.2.val + j < interrupts.val.length),
    Entry s (s.get 13#5 + BitVec.ofNat 32 (12 * j)) interrupts.val[x.2.val + j]
  rows : (s.get 12#5).toNat = tasks.val.length
  row : ∀ k (h : k < tasks.val.length), Row s (s.get 11#5 + BitVec.ofNat 32 (80 * k)) tasks.val[k]

/-- Behind the loop, with no entry left. The machine asks at the end of a
round whether one is left, the model at its beginning. -/
def Out (s0 : State) (interrupts : Slice Interrupt) (x : Bool × Usize) (s : State) : Prop :=
  s.pc = 0x800079da#32 ∧ Wrote [8#5, 9#5, 13#5, 15#5] s0 s ∧ (s.get 15#5 = if x.1 then 1#32 else 0#32) ∧ x.2.val = interrupts.val.length

def R (s0 : State) (interrupts : Slice Interrupt) (tasks : Slice task.Task) (x : Bool × Usize) (s : State) : Prop :=
  Head s0 interrupts tasks x s ∨ Out s0 interrupts x s

/-- Behind the loop: the result in the registers, and of the state `s0`
that the loop began in the memory and every register that the loop does
not write. -/
def Q (s0 : State) (r : Bool) (s : State) : Prop := s.pc = 0x800079da#32 ∧ Wrote [8#5, 9#5, 13#5, 15#5] s0 s ∧ (s.get 15#5 = if r then 1#32 else 0#32)

set_option hygiene false in
/-- The value that the model has now is the one in the registers. -/
local macro "value_holds" : tactic => `(tactic| first
  | (tidy; done)
  | (tidy; (first | (with_reducible assumption) | bv_omega | choices)))

set_option hygiene false in
/-- One round, for an entry of which what the model asks is known. -/
local macro "one_round" : tactic => `(tactic| (
  try casesm* _ ∧ _
  try simp only [hst, bind_ok, lift, idle.receiving]
  repeat' first
    | simp only [bind_ok, bind_assoc_eq, Aeneas.Std.bind_assoc, lift, ↓reduceIte, eq_self, Bool.true_eq_false, Bool.false_eq_true, idle.receiving]

    | split
    | (with_reducible refine Gen.Returns.bind (index_returns _ _) fun _ hb => ?_
       obtain ⟨hb, rfl⟩ := hb
       have hy := hrow _ hb
       first | simp only [row_place _ _ _ hf0] at hy | skip
       have ⟨hy_0⟩ := hy
       obtain ⟨st, hst2, hy_0⟩ := hy.told
       rcases st with _ | x1 | _ | (_ | x2) | x3 | x4 <;> simp only [hst2, Told2, BitVec.add_assoc, BitVec.reduceAdd] at hy_0 ⊢ <;> (try casesm* _ ∧ _))
  all_goals (
    try simp only [bind_ok, lift]
    first
      | (refine Gen.Returns.bind (add_returns _ _) fun n2 hn2 => ?_
         try dsimp only
         try simp only [bind_ok, lift]
         refine Gen.Returns.bind (add_returns _ _) fun i2 hi2 => Gen.Returns.ok_iff.mpr ?_)
      | (refine Gen.Returns.bind (add_returns _ _) fun i2 hi2 => Gen.Returns.ok_iff.mpr ?_)
    show Leads _ (R s0 interrupts tasks (_, i2))
    mstep
    walk_all 0x800079da#32, 0x800079b4#32
    all_goals (
      subst_vars
      try simp only [ones_or, BitVec.zero_or, UScalar.lt_equiv, Nat.not_lt, bne_iff_ne, ne_eq,
        Decidable.not_not, UScalar.eq_equiv_bv_eq] at *
      first
      | (exfalso; omega)
      | (exfalso; simp only [Slice.len_val, Slice.length] at *; bv_omega)
      | (have harr : s.get 13#5 + 12#32 = s.get 14#5 := by with_reducible assumption
         have one := Steps.one hrest (by omega) (by decide) harr
         clear harr
         refine Leads.here (Or.inr ⟨by tidy, by wrote, ?_, by scalar_tac⟩)
         value_holds)
      | (have harr : ¬s.get 13#5 + 12#32 = s.get 14#5 := by with_reducible assumption
         have ⟨rest, two⟩ := Steps.step hrest (by omega) harr
         clear harr
         refine Leads.here (Or.inl ⟨by is_loaded, by tidy, by wrote, ?_, ?_, by scalar_tac, ?_, by first | (tidy; done) | (tidy; exact hrows) | exact hrows, fun k hk => (hrow k hk).of_word (fun a => by tidy) (by first | rfl | tidy) (by tidy) rfl⟩)
         · value_holds
         · exact Steps.of_eq rest (by tidy) (by tidy) (by simp only []; scalar_tac)
         · intro j hj
           simp only [] at hj
           exact (htable (j + 1) (by scalar_tac)).of_word (fun a => by tidy) (by first | rfl | tidy)
             (by tidy; bv_omega) (getElem_congr_idx (by scalar_tac)))))))


set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
theorem round (s0 : State) (interrupts : Slice Interrupt) (tasks : Slice task.Task) : ∀ x s, R s0 interrupts tasks x s →
    Gen.Returns (idle.expected_loop.body tasks interrupts x.1 x.2) (Goes (R s0 interrupts tasks) (Q s0 ) s) := by
  rintro ⟨found, i⟩ s (h | ⟨hpc, hwrote, hl, hi⟩)
  · obtain ⟨hload, hpc, hwrote, hl, hrest, hmore, htable, hrows, hrow⟩ := h
    have he := htable 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero, BitVec.add_zero, ↓reduceIte] at he
    obtain ⟨hf0⟩ := he
    simp only at hl hrest hmore htable hrows hrow ⊢
    unfold idle.expected_loop.body
    simp only []
    split
    case isFalse hc => exact absurd (by scalar_tac) hc
    refine Gen.Returns.bind (index_returns _ _) fun entry ⟨_, he⟩ => ?_
    subst he
    first | (one_round) | fail "refused"
  · try simp only at hl hi ⊢
    unfold idle.expected_loop.body
    try simp only []
    split
    case isTrue hc => exact absurd hc (by scalar_tac)
    exact Gen.Returns.ok_iff.mpr (Leads.here ⟨hpc, hwrote, hl⟩)

/-- The loop: where the model's loop returns a value, the machine arrives
behind the loop with what this file says of that value in the registers,
and has written nothing else. -/
theorem loop (interrupts : Slice Interrupt) (tasks : Slice task.Task) (found : Bool) (i : Usize) (s0 s : State)
    (h : R s0 interrupts tasks (found, i) s) :
    Gen.Returns (idle.expected_loop tasks interrupts found i) fun r => Leads s (Q s0 r) :=
  loop_leads _ (R s0 interrupts tasks) (Q s0 ) (fun ⟨a, b⟩ s h => round s0 interrupts tasks (a, b) s h) (found, i) s h

#print axioms loop

end MC.Find.SelftestRest.Expected
