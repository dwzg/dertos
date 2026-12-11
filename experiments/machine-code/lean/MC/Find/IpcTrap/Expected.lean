import MC.Image.IpcTrap
import MC.Find.Loop

/-!
# The loop at 0x80005980 against `idle.expected_loop`

Written by `tools/find.py` for `crates/dertos-core/src/idle.rs:72`: `found` in `s0`, the entries
through `a1`.

Registers: s0 a1
-/

open MC MC.Image.IpcTrap
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.IpcTrap.Expected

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

/-- A place in the table is one of its rows. -/
theorem below {n : Nat} (h : n < 5) : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega

theorem word_0 (x : Word) : x.toNat = 0 ↔ x = 0#32 := by constructor <;> intro h <;> bv_omega
theorem word_1 (x : Word) : x.toNat = 1 ↔ x = 1#32 := by constructor <;> intro h <;> bv_omega
theorem word_2 (x : Word) : x.toNat = 2 ↔ x = 2#32 := by constructor <;> intro h <;> bv_omega
theorem word_3 (x : Word) : x.toNat = 3 ↔ x = 3#32 := by constructor <;> intro h <;> bv_omega
theorem word_4 (x : Word) : x.toNat = 4 ↔ x = 4#32 := by constructor <;> intro h <;> bv_omega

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

/-- At the first instruction, with entries left. -/
structure Head (s0 : State) (interrupts : Slice Interrupt) (tasks : Slice task.Task) (x : Bool × Usize) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = 0x80005980#32
  wrote : Wrote [8#5, 9#5, 11#5, 15#5] s0 s
  value : s.get 8#5 = if x.1 then 1#32 else 0#32
  c0 : s.get 13#5 = 4#32
  rest : Steps (s.get 11#5) (s.get 12#5) 12 (interrupts.val.length - x.2.val)
  more : x.2.val < interrupts.val.length
  table : ∀ j (h : x.2.val + j < interrupts.val.length),
    Entry s (s.get 11#5 + BitVec.ofNat 32 (12 * j)) interrupts.val[x.2.val + j]
  rows : tasks.val.length = 5
  row0 : ∀ h : 0 < tasks.val.length, Row s (s.get 14#5) tasks.val[0]
  row1 : ∀ h : 1 < tasks.val.length, Row s (s.get 14#5 + 80#32) tasks.val[1]
  row2 : ∀ h : 2 < tasks.val.length, Row s (s.get 14#5 + 160#32) tasks.val[2]
  row3 : ∀ h : 3 < tasks.val.length, Row s (s.get 14#5 + 240#32) tasks.val[3]
  row4 : ∀ h : 4 < tasks.val.length, Row s (s.get 14#5 + 320#32) tasks.val[4]

/-- Behind the loop, with no entry left. The machine asks at the end of a
round whether one is left, the model at its beginning. -/
def Out (s0 : State) (interrupts : Slice Interrupt) (x : Bool × Usize) (s : State) : Prop :=
  s.pc = 0x800059a6#32 ∧ Wrote [8#5, 9#5, 11#5, 15#5] s0 s ∧ (s.get 8#5 = if x.1 then 1#32 else 0#32) ∧ x.2.val = interrupts.val.length

def R (s0 : State) (interrupts : Slice Interrupt) (tasks : Slice task.Task) (x : Bool × Usize) (s : State) : Prop :=
  Head s0 interrupts tasks x s ∨ Out s0 interrupts x s

/-- Behind the loop: the result in the registers, and of the state `s0`
that the loop began in the memory and every register that the loop does
not write. -/
def Q (s0 : State) (r : Bool) (s : State) : Prop := s.pc = 0x800059a6#32 ∧ Wrote [8#5, 9#5, 11#5, 15#5] s0 s ∧ (s.get 8#5 = if r then 1#32 else 0#32)

set_option hygiene false in
/-- The value that the model has now is the one in the registers. -/
local macro "value_holds" : tactic => `(tactic| first
  | (tidy; done)
  | (tidy; (first | (with_reducible assumption) | bv_omega | choices)))

set_option hygiene false in
/-- One round, for an entry of which what the model asks is known. -/
local macro "one_round" : tactic => `(tactic| (
  try casesm* _ ∧ _
  have ⟨hy0_0⟩ := hrow0 (by omega)
  have ⟨hy1_0⟩ := hrow1 (by omega)
  have ⟨hy2_0⟩ := hrow2 (by omega)
  have ⟨hy3_0⟩ := hrow3 (by omega)
  have ⟨hy4_0⟩ := hrow4 (by omega)
  try simp only [hst, bind_ok, lift, idle.receiving]
  repeat' first
    | simp only [bind_ok, bind_assoc_eq, Aeneas.Std.bind_assoc, lift, ↓reduceIte, eq_self, Bool.true_eq_false, Bool.false_eq_true, idle.receiving]

    | split
    | (with_reducible refine Gen.Returns.bind (index_returns _ _) fun _ hb => ?_
       obtain ⟨hb, rfl⟩ := hb
       rw [hrows] at hb
       rcases below hb with hk0 | hk1 | hk2 | hk3 | hk4 <;> (first | simp only [hk0] at * | simp only [hk1] at * | simp only [hk2] at * | simp only [hk3] at * | simp only [hk4] at *) <;> (try simp only [word_0, word_1, word_2, word_3, word_4] at *) <;> first | (have := hk0; rcases hst2 : tasks.val[0].state with _ | x1 | _ | (_ | x2) | x3 | x4 <;> simp only [hst2, Told2, BitVec.add_assoc, BitVec.reduceAdd] at hy0_0 ⊢ <;> (try casesm* _ ∧ _)) | (have := hk1; rcases hst2 : tasks.val[1].state with _ | x1 | _ | (_ | x2) | x3 | x4 <;> simp only [hst2, Told2, BitVec.add_assoc, BitVec.reduceAdd] at hy1_0 ⊢ <;> (try casesm* _ ∧ _)) | (have := hk2; rcases hst2 : tasks.val[2].state with _ | x1 | _ | (_ | x2) | x3 | x4 <;> simp only [hst2, Told2, BitVec.add_assoc, BitVec.reduceAdd] at hy2_0 ⊢ <;> (try casesm* _ ∧ _)) | (have := hk3; rcases hst2 : tasks.val[3].state with _ | x1 | _ | (_ | x2) | x3 | x4 <;> simp only [hst2, Told2, BitVec.add_assoc, BitVec.reduceAdd] at hy3_0 ⊢ <;> (try casesm* _ ∧ _)) | (have := hk4; rcases hst2 : tasks.val[4].state with _ | x1 | _ | (_ | x2) | x3 | x4 <;> simp only [hst2, Told2, BitVec.add_assoc, BitVec.reduceAdd] at hy4_0 ⊢ <;> (try casesm* _ ∧ _)))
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
    walk_all 0x800059a6#32, 0x80005980#32
    all_goals (
      subst_vars
      try simp only [ones_or, BitVec.zero_or, UScalar.lt_equiv, Nat.not_lt, bne_iff_ne, ne_eq,
        Decidable.not_not, UScalar.eq_equiv_bv_eq] at *
      first
      | (exfalso; omega)
      | (exfalso; simp only [Slice.len_val, Slice.length] at *; bv_omega)
      | (have harr : s.get 11#5 + 12#32 = s.get 12#5 := by with_reducible assumption
         have one := Steps.one hrest (by omega) (by decide) harr
         clear harr
         refine Leads.here (Or.inr ⟨by tidy, by wrote, ?_, by scalar_tac⟩)
         value_holds)
      | (have harr : ¬s.get 11#5 + 12#32 = s.get 12#5 := by with_reducible assumption
         have ⟨rest, two⟩ := Steps.step hrest (by omega) harr
         clear harr
         refine Leads.here (Or.inl ⟨by is_loaded, by tidy, by wrote, ?_, ?_, ?_, by scalar_tac, ?_, hrows, fun h => (hrow0 h).of_word (fun a => by tidy) (by first | rfl | tidy) (by tidy) rfl, fun h => (hrow1 h).of_word (fun a => by tidy) (by first | rfl | tidy) (by tidy) rfl, fun h => (hrow2 h).of_word (fun a => by tidy) (by first | rfl | tidy) (by tidy) rfl, fun h => (hrow3 h).of_word (fun a => by tidy) (by first | rfl | tidy) (by tidy) rfl, fun h => (hrow4 h).of_word (fun a => by tidy) (by first | rfl | tidy) (by tidy) rfl⟩)
         · value_holds
         · first | rfl | (tidy; done) | (tidy; with_reducible assumption) | exact ⟨_, rfl, by first | rfl | (tidy; done) | (tidy; with_reducible assumption)⟩ | (simp only [Given]; first | (tidy; done) | (tidy; with_reducible assumption) | (and_intros <;> first | (tidy; done) | (tidy; with_reducible assumption)))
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
  · obtain ⟨hload, hpc, hwrote, hl, hc0, hrest, hmore, htable, hrows, hrow0, hrow1, hrow2, hrow3, hrow4⟩ := h
    have he := htable 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero, BitVec.add_zero, ↓reduceIte] at he
    obtain ⟨hf0⟩ := he
    simp only at hl hrest hmore htable hrows hrow0 hrow1 hrow2 hrow3 hrow4 ⊢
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

end MC.Find.IpcTrap.Expected
