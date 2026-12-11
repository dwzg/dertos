import MC.Image.IpcTrap
import MC.Find.Loop

/-!
# The loop at 0x8000581c against `timer.next_deadline_loop`

Written by `tools/find.py` for `crates/dertos-core/src/timer.rs:45`: `earliest` in `t1 and s2 and s5`, the entries
through `a1`.

Registers: t1 s2 s5 a1
-/

open MC MC.Image.IpcTrap
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.IpcTrap.Next_deadline

/-- A time that is there or not, in three words. -/
def Kept (there low high : Word) : Option U64 → Prop
  | .none => there = 0#32
  | .some x => there = 1#32 ∧ wide low high = x.val

/-- How `state` of an entry lies in memory, seen from the register that the loop
moves, by what the debug information says. -/
def Told (w : Word → Word) (p : Word) : task.TaskState → Prop
  | .Runnable => w (p + 4294967288#32) = 2#32 ∧ w (p + 4294967292#32) = 0#32
  | .Sleeping x1 => w (p + 4294967288#32) = 3#32 ∧ w (p + 4294967292#32) = 0#32 ∧ wide (w (p)) (w (p + 4#32)) = x1.val
  | .Faulted => w (p + 4294967288#32) = 4#32 ∧ w (p + 4294967292#32) = 0#32
  | .Receiving .none => w (p + 4294967288#32) = 0#32 ∧ w (p + 4294967292#32) = 0#32
  | .Receiving (.some x2) => w (p + 4294967288#32) = 1#32 ∧ w (p + 4294967292#32) = 0#32 ∧ wide (w (p)) (w (p + 4#32)) = x2.val
  | .Sending x3 => w (p + 4294967288#32) = 6#32 ∧ w (p + 4294967292#32) = 0#32 ∧ (w (p)).toNat = x3.val
  | .Awaiting x4 => w (p + 4294967288#32) = 7#32 ∧ w (p + 4294967292#32) = 0#32 ∧ (w (p)).toNat = x4.val

/-- One entry, seen from the register that the loop moves. -/
structure Entry (s : State) (p : Word) (t : Task) : Prop where
  f0 : Told s.word p t.state

theorem Entry.of_word {s u : State} {p q : Word} {t t' : Task} (h : Entry s p t)
    (hw : ∀ a, u.word a = s.word a) (hm : u.mem = s.mem) (ep : q = p) (et : t' = t) : Entry u q t' := by
  subst ep et
  have e : u.word = s.word := funext hw
  exact ⟨by first | (rw [e]; exact h.f0) | (rw [hm]; exact h.f0)⟩

/-- In a state whose memory is the same on the bytes of the entry. -/
theorem Entry.kept {s u : State} {p q : Word} {t t' : Task} (h : Entry s p t)
    (hk : MC.Find.Kept s u (p - 32#32) 80) (ep : q = p) (et : t' = t) : Entry u q t' := by
  rw [ep, et]
  obtain ⟨h0⟩ := h
  refine ⟨?_⟩
  · rcases hst : t.state with _ | x1 | _ | (_ | x2) | x3 | x4 <;> simp only [hst, Told] at h0 ⊢ <;>
      first | (simp (disch := first | bv_omega | fail) only [hk.word_at, hk.mem_at]; exact h0) | exact h0


/-- At the first instruction, with entries left. -/
structure Head (s0 : State) (tasks : Slice Task)  (x : Option U64 × Usize) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = 0x8000581c#32
  wrote : Wrote [6#5, 8#5, 9#5, 11#5, 14#5, 15#5, 18#5, 21#5] s0 s
  value : Kept (s.get 6#5) (s.get 18#5) (s.get 21#5) x.1
  c0 : s.get 13#5 = 1#32
  c1 : s.get 16#5 = 3#32
  rest : Steps (s.get 11#5) (s.get 12#5) 80 (tasks.val.length - x.2.val)
  more : x.2.val < tasks.val.length
  table : ∀ j (h : x.2.val + j < tasks.val.length),
    Entry s (s.get 11#5 + BitVec.ofNat 32 (80 * j)) tasks.val[x.2.val + j]

/-- Behind the loop, with no entry left. The machine asks at the end of a
round whether one is left, the model at its beginning. -/
def Out (s0 : State) (tasks : Slice Task) (x : Option U64 × Usize) (s : State) : Prop :=
  s.pc = 0x80005872#32 ∧ Wrote [6#5, 8#5, 9#5, 11#5, 14#5, 15#5, 18#5, 21#5] s0 s ∧ (Kept (s.get 6#5) (s.get 18#5) (s.get 21#5) x.1) ∧ x.2.val = tasks.val.length

def R (s0 : State) (tasks : Slice Task)  (x : Option U64 × Usize) (s : State) : Prop :=
  Head s0 tasks  x s ∨ Out s0 tasks x s

/-- Behind the loop: the result in the registers, and of the state `s0`
that the loop began in the memory and every register that the loop does
not write. -/
def Q (s0 : State) (r : Option U64) (s : State) : Prop := s.pc = 0x80005872#32 ∧ Wrote [6#5, 8#5, 9#5, 11#5, 14#5, 15#5, 18#5, 21#5] s0 s ∧ (Kept (s.get 6#5) (s.get 18#5) (s.get 21#5) r)

set_option hygiene false in
/-- The value that the model has now is the one in the registers. -/
local macro "value_holds" : tactic => `(tactic| first
  | (tidy; done)
  | (tidy; (first | (with_reducible assumption) | bv_omega | choices))
  | (simp only [Kept]; (try simp only [hi0]); first | (tidy; done) | (and_intros <;> first | (tidy; done) | (tidy; first | (with_reducible assumption) | bv_omega | choices | scalar_tac)) | (exfalso; choices)))

set_option hygiene false in
/-- One round, for an entry of which what the model asks is known. -/
local macro "one_round" : tactic => `(tactic| (
  try simp only [hst, Told] at hf0
  try simp only [Kept] at hl
  try casesm* _ ∧ _
  try simp only [hst, bind_ok, lift, timer.wake_time]
  repeat' first
    | simp only [bind_ok, bind_assoc_eq, Aeneas.Std.bind_assoc, lift, ↓reduceIte, eq_self, Bool.true_eq_false, Bool.false_eq_true, timer.wake_time]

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
    show Leads _ (R s0 tasks  (_, i2))
    mstep
    walk_all 0x80005872#32, 0x8000581c#32
    all_goals (
      subst_vars
      try simp only [ones_or, BitVec.zero_or, UScalar.lt_equiv, Nat.not_lt, bne_iff_ne, ne_eq,
        Decidable.not_not, UScalar.eq_equiv_bv_eq] at *
      first
      | (exfalso; omega)
      | (have harr : s.get 11#5 + 80#32 = s.get 12#5 := by with_reducible assumption
         have one := Steps.one hrest (by omega) (by decide) harr
         clear harr
         refine Leads.here (Or.inr ⟨by tidy, by wrote, ?_, by scalar_tac⟩)
         value_holds)
      | (have harr : ¬s.get 11#5 + 80#32 = s.get 12#5 := by with_reducible assumption
         have ⟨rest, two⟩ := Steps.step hrest (by omega) harr
         clear harr
         refine Leads.here (Or.inl ⟨by is_loaded, by tidy, by wrote, ?_, ?_, ?_, ?_, by scalar_tac, ?_⟩)
         · value_holds
         · first | rfl | (tidy; done) | (tidy; with_reducible assumption) | exact ⟨_, rfl, by first | rfl | (tidy; done) | (tidy; with_reducible assumption)⟩ | (simp only [Given]; first | (tidy; done) | (tidy; with_reducible assumption) | (and_intros <;> first | (tidy; done) | (tidy; with_reducible assumption)))
         · first | rfl | (tidy; done) | (tidy; with_reducible assumption) | exact ⟨_, rfl, by first | rfl | (tidy; done) | (tidy; with_reducible assumption)⟩ | (simp only [Given]; first | (tidy; done) | (tidy; with_reducible assumption) | (and_intros <;> first | (tidy; done) | (tidy; with_reducible assumption)))
         · exact Steps.of_eq rest (by tidy) (by tidy) (by simp only []; scalar_tac)
         · intro j hj
           simp only [] at hj
           exact (htable (j + 1) (by scalar_tac)).of_word (fun a => by tidy) (by first | rfl | tidy)
             (by tidy; bv_omega) (getElem_congr_idx (by scalar_tac)))))))


set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
theorem round (s0 : State) (tasks : Slice Task)  : ∀ x s, R s0 tasks  x s →
    Gen.Returns (timer.next_deadline_loop.body tasks x.1 x.2) (Goes (R s0 tasks ) (Q s0 ) s) := by
  rintro ⟨earliest, i⟩ s (h | ⟨hpc, hwrote, hl, hi⟩)
  · obtain ⟨hload, hpc, hwrote, hl, hc0, hc1, hrest, hmore, htable⟩ := h
    have he := htable 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero, BitVec.add_zero, ↓reduceIte] at he
    obtain ⟨hf0⟩ := he
    simp only at hl hrest hmore htable ⊢
    unfold timer.next_deadline_loop.body
    simp only []
    split
    case isFalse hc => exact absurd (by scalar_tac) hc
    refine Gen.Returns.bind (index_returns _ _) fun entry ⟨_, he⟩ => ?_
    subst he
    first | (rcases hst : tasks.val[i.val].state with _ | x1 | _ | (_ | x2) | x3 | x4 <;> rcases earliest with _ | earliest <;> one_round) | fail "refused"
  · try simp only at hl hi ⊢
    unfold timer.next_deadline_loop.body
    try simp only []
    split
    case isTrue hc => exact absurd hc (by scalar_tac)
    exact Gen.Returns.ok_iff.mpr (Leads.here ⟨hpc, hwrote, hl⟩)

/-- The loop: where the model's loop returns a value, the machine arrives
behind the loop with what this file says of that value in the registers,
and has written nothing else. -/
theorem loop (tasks : Slice Task)  (earliest : Option U64) (i : Usize) (s0 s : State)
    (h : R s0 tasks  (earliest, i) s) :
    Gen.Returns (timer.next_deadline_loop tasks earliest i) fun r => Leads s (Q s0 r) :=
  loop_leads _ (R s0 tasks ) (Q s0 ) (fun ⟨a, b⟩ s h => round s0 tasks  (a, b) s h) (earliest, i) s h

#print axioms loop

end MC.Find.IpcTrap.Next_deadline
