import MC.Image.KernelTrap
import MC.Find.Stored

/-!
# The loop at 0x8000578c against `timer.wake_expired_loop`

Written by `tools/find.py` for `crates/dertos-core/src/timer.rs:70`: the loop changes entries of
`tasks`, which it goes through by `a4`, `now` in `s9 and s10`.

Registers: a4 s9 s10
-/

open MC MC.Image.KernelTrap
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.KernelTrap.Wake_expired

/-- How `state` of an entry lies in memory, seen from the register that the loop
moves, by what the debug information says. -/
def Told (w : Word → Word) (p : Word) : task.TaskState → Prop
  | .Runnable => w (p + 24#32) = 2#32 ∧ w (p + 28#32) = 0#32
  | .Sleeping x1 => w (p + 24#32) = 3#32 ∧ w (p + 28#32) = 0#32 ∧ wide (w (p + 32#32)) (w (p + 36#32)) = x1.val
  | .Faulted => w (p + 24#32) = 4#32 ∧ w (p + 28#32) = 0#32
  | .Receiving .none => w (p + 24#32) = 0#32 ∧ w (p + 28#32) = 0#32
  | .Receiving (.some x2) => w (p + 24#32) = 1#32 ∧ w (p + 28#32) = 0#32 ∧ wide (w (p + 32#32)) (w (p + 36#32)) = x2.val
  | .Sending x3 => w (p + 24#32) = 6#32 ∧ w (p + 28#32) = 0#32 ∧ (w (p + 32#32)).toNat = x3.val
  | .Awaiting x4 => w (p + 24#32) = 7#32 ∧ w (p + 28#32) = 0#32 ∧ (w (p + 32#32)).toNat = x4.val

/-- One entry, seen from the register that the loop moves. -/
structure Entry (s : State) (p : Word) (t : Task) : Prop where
  f0 : Told s.word p t.state
  f1 : (s.word (p + 68#32)).toNat = t.depth.val
  f2 : wide (s.word (p + 40#32)) (s.word (p + 44#32)) = t.left.val
  f3 : s.word (p + 72#32) = t.pending.bv
  f4 : (s.mem (p + 76#32)).toNat = t.priority.val
  f5 : wide (s.word (p + 48#32)) (s.word (p + 52#32)) = t.«until».val

/-- An entry in a state whose memory differs only outside the entry. -/
theorem Entry.near {s u : State} {p : Word} {t : Task} (h : Entry s p t)
    (hw : ∀ d : Word, d.toNat + 4 ≤ 80 → u.word (p + d) = s.word (p + d)) : Entry u p t := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  have e0 := hw 0#32 (by decide)
  rw [BitVec.add_zero] at e0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hst : t.state with _ | x1 | _ | (_ | x2) | x3 | x4 <;> simp only [hst, Told] at h0 ⊢ <;>
      simp only [e0, hw 24#32 (by decide), hw 28#32 (by decide), hw 32#32 (by decide), hw 36#32 (by decide)] <;> exact h0
  · first
    | (simp only [e0, hw 68#32 (by decide)]; exact h1)
    | (rw [mem_of_words hw 68#32 (by decide)]; exact h1)
  · first
    | (simp only [e0, hw 40#32 (by decide), hw 44#32 (by decide)]; exact h2)
    | (rw [mem_of_words hw 40#32 (by decide), mem_of_words hw 44#32 (by decide)]; exact h2)
  · first
    | (simp only [e0, hw 72#32 (by decide)]; exact h3)
    | (rw [mem_of_words hw 72#32 (by decide)]; exact h3)
  · first
    | (simp only [e0, hw 76#32 (by decide)]; exact h4)
    | (rw [mem_of_words hw 76#32 (by decide)]; exact h4)
  · first
    | (simp only [e0, hw 48#32 (by decide), hw 52#32 (by decide)]; exact h5)
    | (rw [mem_of_words hw 48#32 (by decide), mem_of_words hw 52#32 (by decide)]; exact h5)

theorem Entry.of_near {s u : State} {p q : Word} {t t' : Task} (h : Entry s p t)
    (hw : ∀ d : Word, d.toNat + 4 ≤ 80 → u.word (p + d) = s.word (p + d)) (ep : q = p) (et : t' = t) :
    Entry u q t' := by
  subst ep et; exact h.near hw

theorem Entry.at {u : State} {p q : Word} {t t' : Task} (h : Entry u p t) (ep : q = p) (et : t' = t) :
    Entry u q t' := by
  subst ep et; exact h

/-- At the first instruction, with entries left: the one of this round
and, in the first round, the second one; in the second round the first
one, which the loop has passed, as the model has it now. -/
structure Head (s0 : State) (now : U64) (x : Slice Task × Usize) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = 0x8000578c#32
  wrote : WroteIn [8#5, 9#5, 10#5, 12#5, 14#5, 15#5] (s0.get 21#5 - 80#32) 160 s0 s
  clear : Apart entry code.size (s0.get 21#5 - 80#32) 160
  r0 : wide (s.get 25#5) (s.get 26#5) = now.val
  c0 : s.get 11#5 = 1#32
  c1 : s.get 13#5 = 3#32
  c2 : s.get 16#5 = 2#32
  count : x.1.val.length = 2
  more : x.2.val < x.1.val.length
  turn : s.get 10#5 = BitVec.ofNat 32 x.2.val
  table : ∀ j (h : x.2.val + j < x.1.val.length),
    Entry s (if j = 0 then s.get 14#5 else s.get 21#5) x.1.val[x.2.val + j]
  near : x.2.val = 0 → s.get 14#5 + 80#32 = s.get 21#5
  here : x.2.val = 1 → s.get 21#5 = s.get 14#5
  done : ∀ (_ : x.2.val = 1) (h : 0 < x.1.val.length), Entry s (s.get 21#5 - 80#32) x.1.val[0]

/-- The table as the machine leaves it: the two entries of a slice, the
second where the register says, the first one entry before it. -/
def Whole (s : State) (r : Slice Task) : Prop :=
  (∀ h : 0 < r.val.length, Entry s (s.get 21#5 - 80#32) r.val[0]) ∧ ∀ h : 1 < r.val.length, Entry s (s.get 21#5) r.val[1]

/-- Behind the loop, with no entry left. The machine asks at the end of a
round whether one is left, the model at its beginning. -/
def Out (s0 : State) (x : Slice Task × Usize) (s : State) : Prop :=
  s.pc = 0x800057e0#32 ∧ WroteIn [8#5, 9#5, 10#5, 12#5, 14#5, 15#5] (s0.get 21#5 - 80#32) 160 s0 s ∧ Whole s x.1 ∧ x.2.val = x.1.val.length

def R (s0 : State) (now : U64) (x : Slice Task × Usize) (s : State) : Prop :=
  Head s0 now x s ∨ Out s0 x s

/-- Behind the loop: the table in memory is the model's result; of the
state `s0` that the loop began in, memory outside the table and every
register that the loop does not write. -/
def Q (s0 : State) (r : Slice Task) (s : State) : Prop :=
  s.pc = 0x800057e0#32 ∧ WroteIn [8#5, 9#5, 10#5, 12#5, 14#5, 15#5] (s0.get 21#5 - 80#32) 160 s0 s ∧ Whole s r

set_option hygiene false in
/-- Where the two entries are, in this round. -/
local macro "placed" : tactic => `(tactic| first | have hpl := hnear hi0 | have hpl := hhere hi0)

set_option hygiene false in
/-- The words of the other entry are as they were. -/
local macro "far" : tactic => `(tactic| (
  intro d hd
  first
  | (tidy; done)
  | (tidy
     repeat rw [State.put_word_ne _ _ (by constructor <;> bv_omega)])))

set_option hygiene false in
/-- An entry of the slice as it is now is one of the slice before. -/
local macro "same" : tactic => `(tactic| first
  | rfl
  | exact getElem_congr_idx (by scalar_tac)
  | ((try simp only [Slice.set_val_eq]); simp (disch := omega) only [List.getElem_set_ne]; first | done | exact getElem_congr_idx (by scalar_tac)))

set_option hygiene false in
/-- A field that the stores of the round leave as it was. -/
local macro "stays" : tactic => `(tactic| (
  tidy
  repeat (first | rw [State.put_word_ne _ _ (by constructor <;> bv_omega)] | rw [State.put_mem_ne _ _ (by bv_omega)])
  first | done | (with_reducible assumption)))

set_option hygiene false in
/-- The entry of this round, as it was or as the stores left it. -/
local macro "this_one" : tactic => `(tactic| first
  | exact hcur.of_near (by far) (by first | (tidy; done) | (tidy; bv_omega)) (by same)
  | (refine Entry.at (p := s.get 14#5) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ (by first | (tidy; done) | (tidy; bv_omega)) rfl <;>
       (simp only [List.getElem_set_self]
        try dsimp only
        first
        | (simp only [Told]
           (repeat' constructor) <;>
             (first | (tidy; done) | (tidy; simp (disch := decide) only [put_word_base, State.put_word_same])))
        | stays)))

set_option hygiene false in
local macro "lengths" : tactic => `(tactic| try simp only [Slice.set_val_eq, List.length_set])

set_option hygiene false in
/-- What the loop left of the state it began in. -/
local macro "wrote_in" : tactic => `(tactic| (
  repeat (with_reducible first | refine WroteIn.jump ?_ _ | refine WroteIn.set ?_ (by decide) _ | refine WroteIn.put ?_ _ _ ?_)
  all_goals first
    | (with_reducible assumption)
    | (rw [hend]; bv_omega)))

set_option hygiene false in
/-- One round, for an entry of which what the model asks is known. -/
local macro "one_round" : tactic => `(tactic| (
  try simp only [hst, Told] at hf0
  try casesm* _ ∧ _
  simp only [hi0] at hturn
  placed
  have hrow : Apart entry code.size (s.get 14#5) 80 := hclear.within (by rw [hend]; bv_omega)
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
    walk_all 0x800057e0#32, 0x8000578c#32
    all_goals (
      subst_vars
      try simp only [ones_or, BitVec.zero_or, UScalar.lt_equiv, Nat.not_lt, bne_iff_ne, ne_eq,
        Decidable.not_not, UScalar.eq_equiv_bv_eq] at *
      have hi1 : i2.val = i.val + 1 := by scalar_tac
      first
      | (exfalso; omega)
      | (exfalso
         simp only [flag_zero, flag_one, wide, BitVec.lt_def, BitVec.le_def, UScalar.le_equiv, UScalar.lt_equiv, not_le, not_lt] at *
         bv_omega)
      | (refine Leads.here (Or.inr ⟨by tidy, by wrote_in, ⟨fun h => ?_, fun h => ?_⟩, by lengths; scalar_tac⟩)
         · try simp only [Slice.set_val_eq, List.length_set] at h ⊢
           exact (hdone (by omega) (by omega)).of_near (by far) (by tidy) (by same)
         · try simp only [Slice.set_val_eq, List.length_set] at h ⊢
           try simp only [hi0] at ⊢
           this_one)
      | (refine Leads.here (Or.inl ⟨by is_loaded, by tidy, by wrote_in, hclear, ?_, ?_, ?_, ?_, by lengths; exact hcount, by lengths; scalar_tac, ?_, ?_, ?_, ?_, ?_⟩)
         · first | rfl | (tidy; done) | (tidy; with_reducible assumption) | exact ⟨_, rfl, by first | rfl | (tidy; done) | (tidy; with_reducible assumption)⟩
         · first | rfl | (tidy; done) | (tidy; with_reducible assumption) | exact ⟨_, rfl, by first | rfl | (tidy; done) | (tidy; with_reducible assumption)⟩
         · first | rfl | (tidy; done) | (tidy; with_reducible assumption) | exact ⟨_, rfl, by first | rfl | (tidy; done) | (tidy; with_reducible assumption)⟩
         · first | rfl | (tidy; done) | (tidy; with_reducible assumption) | exact ⟨_, rfl, by first | rfl | (tidy; done) | (tidy; with_reducible assumption)⟩
         · tidy; first | rfl | (rw [show i2.val = 1 by scalar_tac])
         · intro j hj
           simp only [] at hj
           try simp only [Slice.set_val_eq, List.length_set] at hj ⊢
           obtain rfl : j = 0 := by scalar_tac
           exact (htable 1 (by scalar_tac)).of_near (by far) (by simp only [↓reduceIte, Nat.succ_ne_zero]; tidy) (by same)
         · intro h
           exact absurd h (by scalar_tac)
         · intro _
           tidy
         · intro _ h
           try simp only [Slice.set_val_eq, List.length_set] at h ⊢
           try simp only [hi0] at ⊢
           this_one)))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
theorem round (s0 : State) (now : U64) : ∀ x s, R s0 now x s →
    Gen.Returns (timer.wake_expired_loop.body now x.1 x.2) (Goes (R s0 now) (Q s0) s) := by
  rintro ⟨tasks, i⟩ s (h | ⟨hpc, hwrote, hall, hi⟩)
  · obtain ⟨hload, hpc, hwrote, hclear, hr0, hc0, hc1, hc2, hcount, hmore, hturn, htable, hnear, hhere, hdone⟩ := h
    have he := htable 0 (by omega)
    simp only [Nat.add_zero, ↓reduceIte] at he
    have hcur := he
    obtain ⟨hf0, hf1, hf2, hf3, hf4, hf5⟩ := he
    simp only at hwrote hclear hcount hmore hturn htable hnear hhere hdone ⊢
    have hend : s0.get 21#5 = s.get 21#5 := (hwrote.get (by decide)).symm
    unfold timer.wake_expired_loop.body
    simp only []
    split
    case isFalse hc => exact absurd (by scalar_tac) hc
    refine Gen.Returns.bind (index_returns _ _) fun entry ⟨_, he⟩ => ?_
    subst he
    first | (rcases hst : tasks.val[i.val].state with _ | x1 | _ | (_ | x2) | x3 | x4 <;> rcases (show i.val = 0 ∨ i.val = 1 by omega) with hi0 | hi0 <;> one_round) | fail "refused"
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

end MC.Find.KernelTrap.Wake_expired
