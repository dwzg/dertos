import MC.Image.SelftestConsistent
import MC.Find.Loop
import MC.Find.Nested
import MC.Find.SelftestConsistent.Permitted

/-!
# The loop at 0x800080d8 against `kernel.waits_permitted_loop`

Written by `tools/find.py` for `crates/dertos-core/src/kernel.rs:722`: `ok1` in `s0`, the entries
through `-`.

Registers: s0 -
-/

open MC MC.Image.SelftestConsistent
open Aeneas Aeneas.Std Result ControlFlow dertos_core dertos_core.task dertos_core.config

namespace MC.Find.SelftestConsistent.Waits_permitted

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

theorem Entry.of_word {s u : State} {p q : Word} {t t' : Task} (h : Entry s p t)
    (hw : ∀ a, u.word a = s.word a) (hm : u.mem = s.mem) (ep : q = p) (et : t' = t) : Entry u q t' := by
  subst ep et
  have e : u.word = s.word := funext hw
  exact ⟨by first | (rw [e]; exact h.f0) | (rw [hm]; exact h.f0)⟩

/-- In a state whose memory is the same on the bytes of the entry. -/
theorem Entry.kept {s u : State} {p q : Word} {t t' : Task} (h : Entry s p t)
    (hk : MC.Find.Kept s u p 80) (ep : q = p) (et : t' = t) : Entry u q t' := by
  rw [ep, et]
  obtain ⟨h0⟩ := h
  refine ⟨?_⟩
  · rcases hst : t.state with _ | x1 | _ | (_ | x2) | x3 | x4 <;> simp only [hst, Told] at h0 ⊢ <;>
      first | (simp (disch := first | bv_omega | fail) only [hk.word_at, hk.mem_at]; exact h0) | exact h0

/-- The place of an entry, as the code makes it from the counter. -/
theorem row_at (c b : Word) (n : Nat) (h : c.toNat = n) :
    b + BitVec.ofNat 32 (80 * n) = c <<< 4 + (c <<< 6) + b := by
  subst h; bv_omega


/-- At the first instruction, with entries left. -/
structure Head (s0 : State) (tasks : Slice Task) (channels : Slice config.Channel) (x : Bool × Usize) (s : State) : Prop where
  loaded : Loaded s.mem entry code
  pc : s.pc = 0x800080d8#32
  wrote : Wrote [6#5, 7#5, 8#5, 9#5, 12#5, 14#5, 15#5] s0 s
  value : s.get 8#5 = if x.1 then 1#32 else 0#32
  c0 : s.get 16#5 = 6#32
  cnt : (s.get 7#5).toNat = x.2.val
  len : (s.get 11#5).toNat = tasks.val.length
  more : x.2.val < tasks.val.length
  table : ∀ j (h : j < tasks.val.length),
    Entry s (s.get 10#5 + BitVec.ofNat 32 (80 * j)) tasks.val[j]
  inner_more : 0 < channels.val.length
  inner_rest : Steps (s.get 17#5) (s.get 28#5) 8 channels.val.length
  inner_table : ∀ j (h : j < channels.val.length),
    MC.Find.SelftestConsistent.Permitted.Entry s (s.get 17#5 + BitVec.ofNat 32 (8 * j)) channels.val[j]
  guard0 : s.get 13#5 ≠ 0#32

/-- Behind the loop, with no entry left. The machine asks at the end of a
round whether one is left, the model at its beginning. -/
def Out (s0 : State) (tasks : Slice Task) (x : Bool × Usize) (s : State) : Prop :=
  s.pc = 0x80008124#32 ∧ Wrote [6#5, 7#5, 8#5, 9#5, 12#5, 14#5, 15#5] s0 s ∧ (s.get 8#5 = if x.1 then 1#32 else 0#32) ∧ x.2.val = tasks.val.length

def R (s0 : State) (tasks : Slice Task) (channels : Slice config.Channel) (x : Bool × Usize) (s : State) : Prop :=
  Head s0 tasks channels x s ∨ Out s0 tasks x s

/-- Behind the loop: the result in the registers, and of the state `s0`
that the loop began in the memory and every register that the loop does
not write. -/
def Q (s0 : State) (r : Bool) (s : State) : Prop := s.pc = 0x80008124#32 ∧ Wrote [6#5, 7#5, 8#5, 9#5, 12#5, 14#5, 15#5] s0 s ∧ (s.get 8#5 = if r then 1#32 else 0#32)

set_option hygiene false in
/-- The value that the model has now is the one in the registers. -/
local macro "value_holds" : tactic => `(tactic| first
  | (tidy; done)
  | (tidy; (first | (with_reducible assumption) | bv_omega | choices)))

set_option hygiene false in
/-- One round, for an entry of which what the model asks is known. -/
local macro "one_round" : tactic => `(tactic| (
  try simp only [hst, Told] at hf0
  try casesm* _ ∧ _
  try simp only [BitVec.add_assoc, BitVec.reduceAdd] at *
  try simp only [hst, bind_ok, lift, kernel.partner, kernel.permitted]
  repeat' first
    | simp only [bind_ok, bind_assoc_eq, Aeneas.Std.bind_assoc, lift, ↓reduceIte, eq_self, Bool.true_eq_false, Bool.false_eq_true, kernel.partner, kernel.permitted]

    | (show Gen.Returns (Bind.bind (kernel.permitted_loop _ _ _ _ _) _) _
       refine returns_from ?_ (fun _ h => h)
       mstep
       walk_all 0x800080e4#32
       subst_vars
       mstep
       walk_all 0x80008100#32
       subst_vars
       refine Leads.here ?_
       beta_reduce
       refine returns_through (MC.Find.SelftestConsistent.Permitted.loop _ _ _ _ _ _ _ (Or.inl ⟨by is_loaded, by tidy, Wrote.none _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩)) fun b u hq => ?_
       · first | rfl | (tidy; done) | (tidy; with_reducible assumption) | (tidy; bv_omega)
       · first | rfl | (tidy; done) | (tidy; with_reducible assumption) | (tidy; bv_omega)
       · first | rfl | (tidy; done) | (tidy; with_reducible assumption) | (tidy; bv_omega)
       · exact Steps.of_eq hin_rest (by tidy) (by tidy) (by simp)
       · simpa using hin_more
       · intro j hj
         exact (hin_table j (by simpa using hj)).of_word (fun a => by tidy) (by first | rfl | tidy) (by tidy) (getElem_congr_idx (by simp))
       obtain ⟨hpcu, hwu, hvu⟩ := hq
       have hu := hwu.eq (by decide)
       simp only [List.foldl] at hu
       rw [hpcu] at hu
       generalize u.get 8#5 = v8 at hu hvu
       generalize u.get 9#5 = v9 at hu hvu
       generalize u.get 14#5 = v14 at hu hvu
       generalize u.get 15#5 = v15 at hu hvu
       clear hwu hpcu
       subst hu)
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
    show Leads _ (R s0 tasks channels (_, i2))
    try (show Leads s _; mstep; walk_all 0x800080e4#32; subst_vars)
    mstep
    walk_all 0x80008124#32, 0x800080d8#32, 0x80008100#32
    all_goals (
      subst_vars
      try simp only [ones_or, BitVec.zero_or, UScalar.lt_equiv, Nat.not_lt, bne_iff_ne, ne_eq,
        Decidable.not_not, UScalar.eq_equiv_bv_eq] at *
      try simp only [one_usize] at *
      have hi1 : i2.val = i.val + 1 := by scalar_tac
      first
      | (exfalso; omega)
      | (exfalso; bv_omega)
      | (first | (have harr : s.get 11#5 = s.get 7#5 + 1#32 := by with_reducible assumption) | (have harr : s.get 7#5 + 1#32 = s.get 11#5 := by with_reducible assumption)
         refine Leads.here (Or.inr ⟨by tidy, by wrote, ?_, by first | bv_omega | scalar_tac⟩)
         value_holds)
      | (first | (have harr : ¬s.get 11#5 = s.get 7#5 + 1#32 := by with_reducible assumption) | (have harr : ¬s.get 7#5 + 1#32 = s.get 11#5 := by with_reducible assumption)
         refine Leads.here (Or.inl ⟨by is_loaded, by tidy, by wrote, ?_, ?_, ?_, ?_, by first | bv_omega | scalar_tac, ?_, hin_more, Steps.of_eq hin_rest (by tidy) (by tidy) rfl, fun j hj => (hin_table j hj).of_word (fun a => by tidy) (by first | rfl | tidy) (by tidy) rfl, by first | (tidy; done) | (tidy; with_reducible assumption)⟩)
         · value_holds
         · first | rfl | (tidy; done) | (tidy; with_reducible assumption) | exact ⟨_, rfl, by first | rfl | (tidy; done) | (tidy; with_reducible assumption)⟩ | (simp only [Given]; first | (tidy; done) | (tidy; with_reducible assumption) | (and_intros <;> first | (tidy; done) | (tidy; with_reducible assumption)))
         · tidy; first | bv_omega | scalar_tac
         · first | (tidy; done) | (tidy; with_reducible assumption)
         · intro j hj
           exact (htable j hj).of_word (fun a => by tidy) (by first | rfl | tidy) (by tidy) rfl)))))


set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
theorem round (s0 : State) (tasks : Slice Task) (channels : Slice config.Channel) : ∀ x s, R s0 tasks channels x s →
    Gen.Returns (kernel.waits_permitted_loop.body tasks channels x.1 x.2) (Goes (R s0 tasks channels) (Q s0 ) s) := by
  rintro ⟨ok1, i⟩ s (h | ⟨hpc, hwrote, hl, hi⟩)
  · obtain ⟨hload, hpc, hwrote, hl, hc0, hcnt, hlen, hmore, htable, hin_more, hin_rest, hin_table, hguard0⟩ := h
    have he := htable i.val (by omega)
    simp only [row_at _ _ _ hcnt, BitVec.add_assoc, BitVec.reduceAdd] at he
    obtain ⟨hf0⟩ := he
    simp only at hl hcnt hlen hmore htable hin_more hin_rest hin_table hguard0 ⊢
    unfold kernel.waits_permitted_loop.body
    simp only []
    split
    case isFalse hc => exact absurd (by scalar_tac) hc
    refine Gen.Returns.bind (index_returns _ _) fun entry ⟨_, he⟩ => ?_
    subst he
    first | (rcases hst : tasks.val[i.val].state with _ | x1 | _ | (_ | x2) | x3 | x4 <;> one_round) | fail "refused"
  · try simp only at hl hi ⊢
    unfold kernel.waits_permitted_loop.body
    try simp only []
    split
    case isTrue hc => exact absurd hc (by scalar_tac)
    exact Gen.Returns.ok_iff.mpr (Leads.here ⟨hpc, hwrote, hl⟩)

/-- The loop: where the model's loop returns a value, the machine arrives
behind the loop with what this file says of that value in the registers,
and has written nothing else. -/
theorem loop (tasks : Slice Task) (channels : Slice config.Channel) (ok1 : Bool) (i : Usize) (s0 s : State)
    (h : R s0 tasks channels (ok1, i) s) :
    Gen.Returns (kernel.waits_permitted_loop tasks channels ok1 i) fun r => Leads s (Q s0 r) :=
  loop_leads _ (R s0 tasks channels) (Q s0 ) (fun ⟨a, b⟩ s h => round s0 tasks channels (a, b) s h) (ok1, i) s h

#print axioms loop

end MC.Find.SelftestConsistent.Waits_permitted
