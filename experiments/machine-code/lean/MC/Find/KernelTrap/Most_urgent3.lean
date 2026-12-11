import MC.Image.KernelTrap
import MC.Find.Loop

/-!
# The loop at 0x8000569c against `sched.most_urgent_loop`

Written by `tools/find.py` for `crates/dertos-core/src/sched.rs:28`: `best` in `s1 and t2`, the entries
through `a4`, `receiver` in `a3`.

Registers: s1 t2 a4 a3
-/

open MC MC.Image.KernelTrap
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.KernelTrap.Most_urgent3

/-- A number that is there or not, in two words. -/
def Kept (there word : Word) : Option Usize → Prop
  | .none => there = 0#32
  | .some x => there = 1#32 ∧ word = BitVec.ofNat 32 x.val ∧ x.val < 2 ^ 32

/-- How `state` of an entry lies in memory, seen from the register that the loop
moves, by what the debug information says. -/
def Told (w : Word → Word) (p : Word) : task.TaskState → Prop
  | .Runnable => w (p + 24#32) = 2#32 ∧ w (p + 28#32) = 0#32
  | .Sleeping x2 => w (p + 24#32) = 3#32 ∧ w (p + 28#32) = 0#32 ∧ wide (w (p + 32#32)) (w (p + 36#32)) = x2.val
  | .Faulted => w (p + 24#32) = 4#32 ∧ w (p + 28#32) = 0#32
  | .Receiving .none => w (p + 24#32) = 0#32 ∧ w (p + 28#32) = 0#32
  | .Receiving (.some x3) => w (p + 24#32) = 1#32 ∧ w (p + 28#32) = 0#32 ∧ wide (w (p + 32#32)) (w (p + 36#32)) = x3.val
  | .Sending x4 => w (p + 24#32) = 6#32 ∧ w (p + 28#32) = 0#32 ∧ (w (p + 32#32)).toNat = x4.val
  | .Awaiting x5 => w (p + 24#32) = 7#32 ∧ w (p + 28#32) = 0#32 ∧ (w (p + 32#32)).toNat = x5.val

/-- One entry, seen from the register that the loop moves. -/
structure Entry (s : State) (p : Word) (t : Task) : Prop where
  f0 : (s.mem (p + 76#32)).toNat = t.priority.val
  f1 : Told s.word p t.state

theorem Entry.of_word {s u : State} {p q : Word} {t t' : Task} (h : Entry s p t)
    (hw : ∀ a, u.word a = s.word a) (hm : u.mem = s.mem) (ep : q = p) (et : t' = t) : Entry u q t' := by
  subst ep et
  have e : u.word = s.word := funext hw
  exact ⟨by first | (rw [e]; exact h.f0) | (rw [hm]; exact h.f0), by first | (rw [e]; exact h.f1) | (rw [hm]; exact h.f1)⟩

/-- In a state whose memory is the same on the bytes of the entry. -/
theorem Entry.kept {s u : State} {p q : Word} {t t' : Task} (h : Entry s p t)
    (hk : MC.Find.Kept s u p 80) (ep : q = p) (et : t' = t) : Entry u q t' := by
  rw [ep, et]
  obtain ⟨h0, h1⟩ := h
  refine ⟨?_, ?_⟩
  · first | (simp (disch := first | bv_omega | fail) only [hk.word_at, hk.mem_at]; exact h0) | exact h0
  · rcases hst : t.state with _ | x2 | _ | (_ | x3) | x4 | x5 <;> simp only [hst, Told] at h1 ⊢ <;>
      first | (simp (disch := first | bv_omega | fail) only [hk.word_at, hk.mem_at]; exact h1) | exact h1


/-- At the first instruction, with entries left. -/
structure Head (s0 : State) (tasks : Slice Task) (receiver : Option Usize) (x : Option Usize × Usize) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = 0x8000569c#32
  wrote : Wrote [7#5, 8#5, 9#5, 10#5, 11#5, 14#5, 15#5] s0 s
  value : Kept (s.get 9#5) (s.get 7#5) x.1
  r0 : ∃ x, receiver = some x ∧ (s.get 13#5).toNat = x.val
  count : tasks.val.length = 2
  more : x.2.val < tasks.val.length
  turn : s.get 15#5 = BitVec.ofNat 32 x.2.val
  one0 : s.get 10#5 = BitVec.ofNat 32 x.2.val
  table : ∀ j (h : x.2.val + j < tasks.val.length),
    Entry s (if j = 0 then s.get 14#5 else s.get 21#5) tasks.val[x.2.val + j]
  all0 : ∀ h : 0 < tasks.val.length, Entry s (s.get 5#5) tasks.val[0]
  all1 : ∀ h : 1 < tasks.val.length, Entry s (s.get 5#5 + 80#32) tasks.val[1]

/-- Behind the loop, with no entry left. The machine asks at the end of a
round whether one is left, the model at its beginning. -/
def Out (s0 : State) (tasks : Slice Task) (x : Option Usize × Usize) (s : State) : Prop :=
  s.pc = 0x800056de#32 ∧ Wrote [7#5, 8#5, 9#5, 10#5, 11#5, 14#5, 15#5] s0 s ∧ (Kept (s.get 9#5) (s.get 7#5) x.1) ∧ x.2.val = tasks.val.length

def R (s0 : State) (tasks : Slice Task) (receiver : Option Usize) (x : Option Usize × Usize) (s : State) : Prop :=
  Head s0 tasks receiver x s ∨ Out s0 tasks x s

/-- Behind the loop: the result in the registers, and of the state `s0`
that the loop began in the memory and every register that the loop does
not write. -/
def Q (s0 : State) (r : Option Usize) (s : State) : Prop := s.pc = 0x800056de#32 ∧ Wrote [7#5, 8#5, 9#5, 10#5, 11#5, 14#5, 15#5] s0 s ∧ (Kept (s.get 9#5) (s.get 7#5) r)

set_option hygiene false in
/-- The value that the model has now is the one in the registers. -/
local macro "value_holds" : tactic => `(tactic| first
  | (tidy; done)
  | (tidy; (first | (with_reducible assumption) | bv_omega | choices))
  | (simp only [Kept]; (try simp only [hi0]); first | (tidy; done) | (and_intros <;> first | (tidy; done) | (tidy; first | (with_reducible assumption) | bv_omega | choices | scalar_tac)) | (exfalso; choices)))

set_option hygiene false in
/-- One round, for an entry of which what the model asks is known. -/
local macro "one_round" : tactic => `(tactic| (
  try simp only [hst, Told] at hf1
  try simp only [Kept] at hl
  try casesm* _ ∧ _
  simp only [hi0] at hturn hone0
  have ⟨hz0_0, hz0_1⟩ := hall0 (by omega)
  try simp only [BitVec.add_assoc, BitVec.reduceAdd] at hz0_0 hz0_1
  have ⟨hz1_0, hz1_1⟩ := hall1 (by omega)
  try simp only [BitVec.add_assoc, BitVec.reduceAdd] at hz1_0 hz1_1
  try simp only [hst, bind_ok, lift, sched.wanted]
  repeat' first
    | simp only [bind_ok, bind_assoc_eq, Aeneas.Std.bind_assoc, lift, ↓reduceIte, eq_self, Bool.true_eq_false, Bool.false_eq_true, sched.wanted]

    | split
    | (with_reducible refine Gen.Returns.bind (index_returns _ _) fun _ hb => ?_
       obtain ⟨hb, rfl⟩ := hb
       rw [hcount] at hb
       rcases first_or_second hb with hb0 | hb0 <;> simp only [hb0] at *)
  all_goals (
    try simp only [bind_ok, lift]
    first
      | (refine Gen.Returns.bind (add_returns _ _) fun n2 hn2 => ?_
         try dsimp only
         try simp only [bind_ok, lift]
         refine Gen.Returns.bind (add_returns _ _) fun i2 hi2 => Gen.Returns.ok_iff.mpr ?_)
      | (refine Gen.Returns.bind (add_returns _ _) fun i2 hi2 => Gen.Returns.ok_iff.mpr ?_)
    show Leads _ (R s0 tasks _ (_, i2))
    mstep
    walk_all 0x800056de#32, 0x8000569c#32
    all_goals (
      subst_vars
      try simp only [hi0] at *
      try simp only [ones_or, BitVec.zero_or, UScalar.lt_equiv, Nat.not_lt, bne_iff_ne, ne_eq,
        Decidable.not_not, UScalar.eq_equiv_bv_eq] at *
      first
      | (exfalso; omega)
      | (refine Leads.here (Or.inr ⟨by tidy, by wrote, ?_, by scalar_tac⟩)
         value_holds)
      | (refine Leads.here (Or.inl ⟨by is_loaded, by tidy, by wrote, ?_, ?_, hcount, by scalar_tac, ?_, ?_, ?_, fun h => (hall0 h).of_word (fun a => by tidy) (by first | rfl | tidy) (by tidy) rfl, fun h => (hall1 h).of_word (fun a => by tidy) (by first | rfl | tidy) (by tidy) rfl⟩)
         · value_holds
         · first | rfl | (tidy; done) | (tidy; with_reducible assumption) | exact ⟨_, rfl, by first | rfl | (tidy; done) | (tidy; with_reducible assumption)⟩ | (simp only [Given]; first | (tidy; done) | (tidy; with_reducible assumption) | (and_intros <;> first | (tidy; done) | (tidy; with_reducible assumption)))
         · tidy; first | rfl | (rw [show i2.val = 1 by scalar_tac])
         · tidy; first | rfl | (rw [show i2.val = 1 by scalar_tac])
         · intro j hj
           obtain rfl : j = 0 := by scalar_tac
           exact (htable 1 (by scalar_tac)).of_word (fun a => by tidy) (by first | rfl | tidy)
             (by simp only [↓reduceIte, Nat.succ_ne_zero]; tidy) (getElem_congr_idx (by scalar_tac)))))))


set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
theorem round (s0 : State) (tasks : Slice Task) (receiver : Option Usize) : ∀ x s, R s0 tasks receiver x s →
    Gen.Returns (sched.most_urgent_loop.body tasks receiver x.1 x.2) (Goes (R s0 tasks receiver) (Q s0 ) s) := by
  rintro ⟨best, i⟩ s (h | ⟨hpc, hwrote, hl, hi⟩)
  · obtain ⟨hload, hpc, hwrote, hl, hr0, hcount, hmore, hturn, hone0, htable, hall0, hall1⟩ := h
    have he := htable 0 (by omega)
    obtain ⟨_, rfl, hr0⟩ := hr0
    simp only [Nat.mul_zero, Nat.add_zero, BitVec.add_zero, ↓reduceIte] at he
    obtain ⟨hf0, hf1⟩ := he
    simp only at hl hcount hmore hturn hone0 htable hall0 hall1 ⊢
    unfold sched.most_urgent_loop.body
    simp only []
    split
    case isFalse hc => exact absurd (by scalar_tac) hc
    refine Gen.Returns.bind (index_returns _ _) fun entry ⟨_, he⟩ => ?_
    subst he
    first | (rcases hst : tasks.val[i.val].state with _ | x2 | _ | (_ | x3) | x4 | x5 <;> rcases best with _ | best <;> rcases (show i.val = 0 ∨ i.val = 1 by omega) with hi0 | hi0 <;> one_round) | fail "refused"
  · try simp only at hl hi ⊢
    unfold sched.most_urgent_loop.body
    try simp only []
    split
    case isTrue hc => exact absurd hc (by scalar_tac)
    exact Gen.Returns.ok_iff.mpr (Leads.here ⟨hpc, hwrote, hl⟩)

/-- The loop: where the model's loop returns a value, the machine arrives
behind the loop with what this file says of that value in the registers,
and has written nothing else. -/
theorem loop (tasks : Slice Task) (receiver : Option Usize) (best : Option Usize) (i : Usize) (s0 s : State)
    (h : R s0 tasks receiver (best, i) s) :
    Gen.Returns (sched.most_urgent_loop tasks receiver best i) fun r => Leads s (Q s0 r) :=
  loop_leads _ (R s0 tasks receiver) (Q s0 ) (fun ⟨a, b⟩ s h => round s0 tasks receiver (a, b) s h) (best, i) s h

#print axioms loop

end MC.Find.KernelTrap.Most_urgent3
