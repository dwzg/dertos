import MC.Image.IpcTrap
import MC.Find.Stored

/-!
# The loop at 0x800057b0 against `timer.wake_expired_loop`

Written by `tools/find.py` for `crates/dertos-core/src/timer.rs:70`: the loop changes entries of
`tasks`, which it goes through by `a0`, `now` in `s10 and s6`.

Registers: a0 s10 s6
-/

open MC MC.Image.IpcTrap
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.IpcTrap.Wake_expired

/-- How `state` of an entry lies in memory, seen from the register that the loop
moves, by what the debug information says. -/
def Told (w : Word → Word) (p : Word) : task.TaskState → Prop
  | .Runnable => w (p) = 2#32 ∧ w (p + 4#32) = 0#32
  | .Sleeping x1 => w (p) = 3#32 ∧ w (p + 4#32) = 0#32 ∧ wide (w (p + 8#32)) (w (p + 12#32)) = x1.val
  | .Faulted => w (p) = 4#32 ∧ w (p + 4#32) = 0#32
  | .Receiving .none => w (p) = 0#32 ∧ w (p + 4#32) = 0#32
  | .Receiving (.some x2) => w (p) = 1#32 ∧ w (p + 4#32) = 0#32 ∧ wide (w (p + 8#32)) (w (p + 12#32)) = x2.val
  | .Sending x3 => w (p) = 6#32 ∧ w (p + 4#32) = 0#32 ∧ (w (p + 8#32)).toNat = x3.val
  | .Awaiting x4 => w (p) = 7#32 ∧ w (p + 4#32) = 0#32 ∧ (w (p + 8#32)).toNat = x4.val

/-- One entry, seen from the register that the loop moves. -/
structure Entry (s : State) (p : Word) (t : Task) : Prop where
  f0 : Told s.word p t.state
  f1 : (s.word (p + 44#32)).toNat = t.depth.val
  f2 : wide (s.word (p + 16#32)) (s.word (p + 20#32)) = t.left.val
  f3 : s.word (p + 48#32) = t.pending.bv
  f4 : (s.mem (p + 52#32)).toNat = t.priority.val
  f5 : wide (s.word (p + 24#32)) (s.word (p + 28#32)) = t.«until».val

/-- An entry in a state whose memory differs only outside the entry. -/
theorem Entry.near {s u : State} {p : Word} {t : Task} (h : Entry s p t)
    (hw : ∀ d : Word, d.toNat + 4 ≤ 80 → u.word (p + d) = s.word (p + d)) : Entry u p t := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  have e0 := hw 0#32 (by decide)
  rw [BitVec.add_zero] at e0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hst : t.state with _ | x1 | _ | (_ | x2) | x3 | x4 <;> simp only [hst, Told] at h0 ⊢ <;>
      simp only [e0, hw 4#32 (by decide), hw 8#32 (by decide), hw 12#32 (by decide)] <;> exact h0
  · first
    | (simp only [e0, hw 44#32 (by decide)]; exact h1)
    | (rw [mem_of_words hw 44#32 (by decide)]; exact h1)
  · first
    | (simp only [e0, hw 16#32 (by decide), hw 20#32 (by decide)]; exact h2)
    | (rw [mem_of_words hw 16#32 (by decide), mem_of_words hw 20#32 (by decide)]; exact h2)
  · first
    | (simp only [e0, hw 48#32 (by decide)]; exact h3)
    | (rw [mem_of_words hw 48#32 (by decide)]; exact h3)
  · first
    | (simp only [e0, hw 52#32 (by decide)]; exact h4)
    | (rw [mem_of_words hw 52#32 (by decide)]; exact h4)
  · first
    | (simp only [e0, hw 24#32 (by decide), hw 28#32 (by decide)]; exact h5)
    | (rw [mem_of_words hw 24#32 (by decide), mem_of_words hw 28#32 (by decide)]; exact h5)

theorem Entry.of_near {s u : State} {p q : Word} {t t' : Task} (h : Entry s p t)
    (hw : ∀ d : Word, d.toNat + 4 ≤ 80 → u.word (p + d) = s.word (p + d)) (ep : q = p) (et : t' = t) :
    Entry u q t' := by
  subst ep et; exact h.near hw

theorem Entry.at {u : State} {p q : Word} {t t' : Task} (h : Entry u p t) (ep : q = p) (et : t' = t) :
    Entry u q t' := by
  subst ep et; exact h

/-- At the first instruction, with entries left: those from here on, and
those that the loop has passed, as the model has them now. -/
structure Head (s0 : State) (now : U64) (x : Slice Task × Usize) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = 0x800057b0#32
  wrote : WroteIn [8#5, 9#5, 10#5, 13#5, 15#5] (s0.get 11#5 - BitVec.ofNat 32 (80 * x.1.val.length)) (80 * x.1.val.length) s0 s
  fits : 80 * x.1.val.length < 2 ^ 32
  clear : Apart entry code.size (s0.get 11#5 - BitVec.ofNat 32 (80 * x.1.val.length)) (80 * x.1.val.length)
  r0 : wide (s.get 26#5) (s.get 22#5) = now.val
  c0 : s.get 12#5 = 1#32
  c1 : s.get 14#5 = 3#32
  c2 : s.get 16#5 = 2#32
  rest : Steps (s.get 10#5) (s.get 11#5) 80 (x.1.val.length - x.2.val)
  more : x.2.val < x.1.val.length
  table : ∀ j (h : x.2.val + j < x.1.val.length),
    Entry s (s.get 10#5 + BitVec.ofNat 32 (80 * j)) x.1.val[x.2.val + j]
  done : ∀ k (h : k < x.2.val) (h' : k < x.1.val.length),
    Entry s (s.get 10#5 - BitVec.ofNat 32 (80 * (x.2.val - k))) x.1.val[k]

/-- The table as the machine leaves it: every entry of a slice, counted
back from where the register stops. -/
def Whole (s : State) (r : Slice Task) : Prop :=
  ∀ k (h : k < r.val.length), Entry s (s.get 11#5 - BitVec.ofNat 32 (80 * (r.val.length - k))) r.val[k]

/-- Behind the loop, with no entry left. The machine asks at the end of a
round whether one is left, the model at its beginning. -/
def Out (s0 : State) (x : Slice Task × Usize) (s : State) : Prop :=
  s.pc = 0x80005802#32 ∧ WroteIn [8#5, 9#5, 10#5, 13#5, 15#5] (s0.get 11#5 - BitVec.ofNat 32 (80 * x.1.val.length)) (80 * x.1.val.length) s0 s ∧ Whole s x.1 ∧ x.2.val = x.1.val.length

def R (s0 : State) (now : U64) (x : Slice Task × Usize) (s : State) : Prop :=
  Head s0 now x s ∨ Out s0 x s

/-- Behind the loop: the table in memory is the model's result; of the
state `s0` that the loop began in, memory outside the table and every
register that the loop does not write. -/
def Q (s0 : State) (r : Slice Task) (s : State) : Prop :=
  s.pc = 0x80005802#32 ∧ WroteIn [8#5, 9#5, 10#5, 13#5, 15#5] (s0.get 11#5 - BitVec.ofNat 32 (80 * r.val.length)) (80 * r.val.length) s0 s ∧ Whole s r

set_option hygiene false in
/-- A word of another entry is apart from a word that the round stores. -/
local macro "apart" : tactic => `(tactic| first
  | ((with_reducible refine back_apart (c := 80) ?_ ?_ hd ?_) <;> (first | omega | bv_omega))
  | ((with_reducible refine ahead_apart (c := 80) ?_ ?_ hd ?_) <;> (first | omega | bv_omega)))

set_option hygiene false in
/-- The words of another entry are as they were. -/
local macro "far" : tactic => `(tactic| (
  intro d hd
  first
  | (tidy; done)
  | (tidy
     repeat rw [State.put_word_ne _ _ (by apart)])))

set_option hygiene false in
/-- An entry of the slice as it is now is one of the slice before. -/
local macro "same" : tactic => `(tactic| first
  | exact getElem_congr_idx (by scalar_tac)
  | ((try simp only [Slice.set_val_eq]); simp (disch := omega) only [List.getElem_set_ne]; first | done | exact getElem_congr_idx (by scalar_tac)))

set_option hygiene false in
/-- A field that the stores of the round leave as it was. -/
local macro "stays" : tactic => `(tactic| (
  tidy
  repeat (first | rw [State.put_word_ne _ _ (by constructor <;> bv_omega)] | rw [State.put_mem_ne _ _ (by bv_omega)])
  first | done | (with_reducible assumption)))

set_option hygiene false in
/-- An entry that the loop has passed: one passed before, or the one of
this round, as it was or as the stores left it. -/
local macro "passed" : tactic => `(tactic| (
  rcases Nat.lt_or_eq_of_le (show k ≤ i.val by scalar_tac) with hki | hki
  · exact (hdone k hki (by scalar_tac)).of_near (by far) (by tidy; bv_omega) (by same)
  · subst hki
    first
    | exact hcur.of_near (by far) (by tidy; bv_omega) (by same)
    | (refine Entry.at (p := s.get 10#5) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ (by tidy; bv_omega) rfl <;>
         (simp only [List.getElem_set_self]
          try dsimp only
          first
          | (simp only [Told]
             (repeat' constructor) <;>
               (first | (tidy; done) | (tidy; simp (disch := decide) only [put_word_base, State.put_word_same])))
          | stays))))

set_option hygiene false in
local macro "lengths" : tactic => `(tactic| try simp only [Slice.set_val_eq, List.length_set])

set_option hygiene false in
/-- What the loop left of the state it began in. -/
local macro "wrote_in" : tactic => `(tactic| (
  lengths
  repeat (with_reducible first | refine WroteIn.jump ?_ _ | refine WroteIn.set ?_ (by decide) _ | refine WroteIn.put ?_ _ _ ?_)
  all_goals first
    | (with_reducible assumption)
    | (rw [hend]; exact Steps.word_inside hrest (by omega) (by omega) hfits (by bv_omega))))

set_option hygiene false in
/-- One round, for an entry of which what the model asks is known. -/
local macro "one_round" : tactic => `(tactic| (
  try simp only [hst, Told] at hf0
  try casesm* _ ∧ _
  try simp only [hst, bind_ok, lift, timer.wake_time]
  repeat' first
    | simp only [bind_ok, bind_assoc_eq, Aeneas.Std.bind_assoc, lift, ↓reduceIte, eq_self, Bool.true_eq_false, Bool.false_eq_true, timer.wake_time]
    | split
    | (with_reducible refine Gen.Returns.bind (index_mut_returns _ _) fun _ hb => ?_
       obtain ⟨hb, rfl⟩ := hb)
  all_goals (
    try simp only [bind_ok, lift]
    refine Gen.Returns.bind (add_returns _ _) fun i2 hi2 => Gen.Returns.ok_iff.mpr ?_
    show Leads _ (R s0 now (_, i2))
    mstep
    walk_all 0x80005802#32, 0x800057b0#32
    all_goals (
      subst_vars
      try simp only [ones_or, BitVec.zero_or, UScalar.lt_equiv, Nat.not_lt, bne_iff_ne, ne_eq,
        Decidable.not_not, UScalar.eq_equiv_bv_eq] at *
      have hi1 : i2.val = i.val + 1 := by scalar_tac
      first
      | (exfalso; omega)
      | (exfalso; bv_omega)
      | (exfalso
         simp only [flag_zero, flag_one, wide, BitVec.lt_def, BitVec.le_def, UScalar.le_equiv, UScalar.lt_equiv, not_le, not_lt] at *
         bv_omega)
      | (have harr : s.get 10#5 + 80#32 = s.get 11#5 := by with_reducible assumption
         have one := Steps.one hrest (by omega) (by decide) harr
         refine Leads.here (Or.inr ⟨by tidy, by wrote_in, ?_, by lengths; scalar_tac⟩)
         intro k hk
         try simp only [Slice.set_val_eq, List.length_set] at hk ⊢
         passed)
      | (have harr : ¬s.get 10#5 + 80#32 = s.get 11#5 := by with_reducible assumption
         have ⟨rest, two⟩ := Steps.step hrest (by omega) harr
         refine Leads.here (Or.inl ⟨by is_loaded, by tidy, by wrote_in, by lengths; exact hfits, by lengths; exact hclear, ?_, ?_, ?_, ?_, ?_, by lengths; scalar_tac, ?_, ?_⟩)
         · first | rfl | (tidy; done) | (tidy; with_reducible assumption) | exact ⟨_, rfl, by first | rfl | (tidy; done) | (tidy; with_reducible assumption)⟩
         · first | rfl | (tidy; done) | (tidy; with_reducible assumption) | exact ⟨_, rfl, by first | rfl | (tidy; done) | (tidy; with_reducible assumption)⟩
         · first | rfl | (tidy; done) | (tidy; with_reducible assumption) | exact ⟨_, rfl, by first | rfl | (tidy; done) | (tidy; with_reducible assumption)⟩
         · first | rfl | (tidy; done) | (tidy; with_reducible assumption) | exact ⟨_, rfl, by first | rfl | (tidy; done) | (tidy; with_reducible assumption)⟩
         · exact Steps.of_eq rest (by tidy) (by tidy) (by lengths; scalar_tac)
         · intro j hj
           simp only [] at hj
           try simp only [Slice.set_val_eq, List.length_set] at hj ⊢
           exact (htable (j + 1) (by scalar_tac)).of_near (by far) (by tidy; bv_omega) (by same)
         · intro k hk hk'
           try simp only [Slice.set_val_eq, List.length_set] at hk hk' ⊢
           passed)))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
theorem round (s0 : State) (now : U64) : ∀ x s, R s0 now x s →
    Gen.Returns (timer.wake_expired_loop.body now x.1 x.2) (Goes (R s0 now) (Q s0) s) := by
  rintro ⟨tasks, i⟩ s (h | ⟨hpc, hwrote, hall, hi⟩)
  · obtain ⟨hload, hpc, hwrote, hfits, hclear, hr0, hc0, hc1, hc2, hrest, hmore, htable, hdone⟩ := h
    have he := htable 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero, BitVec.add_zero] at he
    have hcur := he
    obtain ⟨hf0, hf1, hf2, hf3, hf4, hf5⟩ := he
    simp only at hwrote hfits hclear hrest hmore htable hdone ⊢
    have hend : s0.get 11#5 = s.get 11#5 := (hwrote.get (by decide)).symm
    have hrow : Apart entry code.size (s.get 10#5) 80 :=
      hclear.within (by rw [hend]; exact Steps.inside hrest (by omega) (by omega) hfits)
    unfold timer.wake_expired_loop.body
    simp only []
    split
    case isFalse hc => exact absurd (by scalar_tac) hc
    refine Gen.Returns.bind (index_returns _ _) fun entry ⟨_, he⟩ => ?_
    subst he
    first | (rcases hst : tasks.val[i.val].state with _ | x1 | _ | (_ | x2) | x3 | x4 <;> one_round) | fail "refused"
  · try simp only at hi hall hwrote ⊢
    unfold timer.wake_expired_loop.body
    try simp only []
    split
    case isTrue hc => exact absurd hc (by scalar_tac)
    exact Gen.Returns.ok_iff.mpr (Leads.here ⟨hpc, hwrote, hall⟩)

/-- The loop: where the model's loop returns a slice, the machine arrives
behind the loop with that slice as its table in memory, and has written
nothing else. -/
theorem loop (now : U64) (tasks : Slice Task) (i : Usize) (s0 s : State)
    (h : R s0 now (tasks, i) s) :
    Gen.Returns (timer.wake_expired_loop tasks now i) fun r => Leads s (Q s0 r) :=
  loop_leads _ (R s0 now) (Q s0) (fun ⟨a, b⟩ s h => round s0 now (a, b) s h) (tasks, i) s h

#print axioms loop

end MC.Find.IpcTrap.Wake_expired
