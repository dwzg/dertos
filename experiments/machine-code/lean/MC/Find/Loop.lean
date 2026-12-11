import MC.Rv32
import MC.Gen.Model

/-!
# A loop of the machine against a loop of a model

Proven once, for every loop: if each round of the model that returns a
value is matched by the machine going from a state that `R` ties to the
model's values to a state that `R` ties to the next ones, or that `Q` ties
to the result, then where the model's loop returns a value the machine
arrives in a state that `Q` ties to it. What is left for one loop is one
round.
-/

open Aeneas Aeneas.Std Result ControlFlow MC

namespace MC.Find

/-- The state `u` has the memory of `t`, and its registers but for those
of `rs`: what code without stores leaves of the state it began in. -/
def Wrote (rs : List Reg) (t u : State) : Prop :=
  u.mem = t.mem ∧ ∀ q, q ∉ rs → u.reg q = t.reg q

theorem Wrote.none (rs : List Reg) (t : State) : Wrote rs t t := ⟨rfl, fun _ _ => rfl⟩

theorem Wrote.jump {rs : List Reg} {t u : State} (h : Wrote rs t u) (p : Word) :
    Wrote rs t (u.jump p) :=
  ⟨by rw [State.jump_mem]; exact h.1, fun q hq => by rw [State.jump_reg]; exact h.2 q hq⟩

theorem Wrote.set {rs : List Reg} {t u : State} (h : Wrote rs t u) {r : Reg} (hr : r ∈ rs)
    (v : Word) : Wrote rs t (u.set r v) :=
  ⟨by rw [State.set_mem]; exact h.1, fun q hq => by
    have ne : q ≠ r := fun e => hq (e ▸ hr)
    rw [State.set_reg _ _ ne]; exact h.2 q hq⟩

/-- Such a state is the one it began in with those registers written and
the program counter moved. -/
theorem Wrote.eq {rs : List Reg} {t u : State} (h : Wrote rs t u) (hz : 0#5 ∉ rs) :
    u = (rs.foldl (fun w r => w.set r (u.get r)) t).jump u.pc :=
  State.frame rs hz h.2 h.1

/-- A state reached by writes to registers of the list has written no
other. -/
macro "wrote" : tactic => `(tactic|
  (repeat (with_reducible first | refine Wrote.jump ?_ _ | refine Wrote.set ?_ (by decide) _)
   with_reducible assumption))

/-- Where the machine gets to in a round: to a state for the next round,
or to one for the result. -/
def Goes {α β : Type} (R : α → State → Prop) (Q : β → State → Prop) (s : State) :
    ControlFlow α β → Prop
  | .cont y => Leads s (R y)
  | .done r => Leads s (Q r)

theorem loop_leads {α β : Type} (mbody : α → Result (ControlFlow α β))
    (R : α → State → Prop) (Q : β → State → Prop)
    (round : ∀ x s, R x s → Gen.Returns (mbody x) (Goes R Q s)) :
    ∀ x s, R x s → Gen.Returns (loop mbody x) fun r => Leads s (Q r) := by
  refine loop.fixpoint_induct mbody
    (fun f => ∀ x s, R x s → Gen.Returns (f x) fun r => Leads s (Q r)) ?_ ?_
  · exact Lean.Order.admissible_pi _ fun x => Lean.Order.admissible_pi _ fun s =>
      Lean.Order.admissible_pi _ fun _ =>
        Lean.Order.admissible_apply (fun _ m => Gen.Returns m _) x (Gen.Returns.admissible _)
  · intro f ih x s hR
    refine Gen.Returns.bind (round x s hR) fun c hc => ?_
    cases c with
    | cont y =>
      obtain ⟨n, t, hrun, hR'⟩ := hc
      exact (ih y t hR').imp fun r h => Leads.then ⟨n, t, hrun, rfl⟩ fun u hu => hu ▸ h
    | done r => exact Gen.Returns.ok_iff.mpr hc

#print axioms loop_leads

/-- A checked addition of the model that returns a value returns the sum. -/
theorem add_returns {ty} (x y : UScalar ty) : Gen.Returns (x + y) fun z => z.val = x.val + y.val := by
  refine Gen.Returns.iff.mpr fun z h => ?_
  have := UScalar.add_equiv x y
  rw [h] at this
  exact this.2.1

/-- Reading an entry of a slice that returns a value returns that entry. -/
theorem index_returns {α : Type} (v : Slice α) (i : Usize) :
    Gen.Returns (Slice.index_usize v i) fun x => ∃ h : i.val < v.val.length, x = v.val[i.val] :=
  Gen.Returns.iff.mpr fun _ h => Gen.index_ok h

/-- A step that arrives was the last one. -/
theorem Steps.one {a b : Word} {c n : Nat} (h : Steps a b c n) (hn : 0 < n) (hc : 0 < c)
    (e : a + BitVec.ofNat 32 c = b) : n = 1 := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  cases n with
  | zero => rfl
  | succ n => exact absurd e (of_eq_false (h.more hc))

/-- A step that does not arrive leaves one step less, and at least one. -/
theorem Steps.step {a b : Word} {c n : Nat} (h : Steps a b c n) (hn : 0 < n)
    (e : ¬a + BitVec.ofNat 32 c = b) : Steps (a + BitVec.ofNat 32 c) b c (n - 1) ∧ 1 < n := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  cases n with
  | zero => exact absurd (of_eq_true h.last) e
  | succ n => exact ⟨h.next, by omega⟩

theorem Steps.of_eq {a b a' b' : Word} {c n n' : Nat} (h : Steps a b c n) (ea : a' = a)
    (eb : b' = b) (en : n' = n) : Steps a' b' c n' := by subst ea eb en; exact h

theorem ones_or (v : Word) : 4294967295#32 ||| v = 4294967295#32 := by
  show BitVec.allOnes 32 ||| v = BitVec.allOnes 32
  first | exact BitVec.allOnes_or | (ext i hi; simp)

theorem lt_one (v : Word) : v < 1#32 ↔ v = 0#32 := by
  constructor <;> intro h <;> bv_omega

/-- What a comparison leaves in a register, read back. -/
theorem flag_zero (c : Prop) [Decidable c] : (if c then 1#32 else 0#32) = 0#32 ↔ ¬c := by
  by_cases h : c <;> simp [h]

theorem flag_one (c : Prop) [Decidable c] : (if c then 1#32 else 0#32) = 1#32 ↔ c := by
  by_cases h : c <;> simp [h]

/-- Two comparisons joined, read back. -/
theorem flags_zero (c d : Prop) [Decidable c] [Decidable d] :
    ((if c then 1#32 else 0#32) &&& (if d then 1#32 else 0#32)) = 0#32 ↔ ¬(c ∧ d) := by
  by_cases h : c <;> by_cases k : d <;> simp [h, k]

/-- The number one of the model. -/
theorem one_usize : (1#usize : Aeneas.Std.Usize).val = 1 := by scalar_tac

/-- A place in a table of two entries is the first or the second. -/
theorem first_or_second {n : Nat} (h : n < 2) : n = 0 ∨ n = 1 := by omega

/-- A word with its last bit set has it set. -/
theorem or_one_and_one (x : Word) : (x ||| 1#32) &&& 1#32 = 0#32 ↔ False := by
  refine ⟨fun h => ?_, False.elim⟩
  have h0 := congrArg (fun v : Word => v.getLsbD 0) h
  simp at h0

theorem zero_u32 : (0#u32).bv = 0#32 := rfl

/-- The bits `b` without those of `x` are none: every bit of `b` is one of `x`. -/
theorem andn_zero (x b : Word) : (x ^^^ 4294967295#32) &&& b = 0#32 ↔ b &&& x = b := by
  rw [show (4294967295#32 : Word) = BitVec.allOnes 32 from rfl, BitVec.xor_allOnes]
  constructor
  · intro h; ext i hi; have := congrArg (fun v : Word => v[i]) h
    simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero] at this ⊢
    cases hb : b[i] <;> cases hx : x[i] <;> simp_all
  · intro h; ext i hi; have := congrArg (fun v : Word => v[i]) h
    simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero] at this ⊢
    cases hb : b[i] <;> cases hx : x[i] <;> simp_all

/-- The number that two words hold, the low one first. A name of its own,
so that nothing computes with it before it is asked to. -/
def wide (low high : Word) : Nat := low.toNat + 4294967296 * high.toNat

/-- Closes a goal about a value that is a choice between words, by taking
every choice apart; where a choice cannot be, by what the words are as
bits, and then as numbers. -/
macro "choices" : tactic => `(tactic|
  (try simp only [lt_one, flags_zero, flag_zero, flag_one, or_one_and_one, zero_u32, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, andn_zero] at *
   repeat' split
   all_goals first
     | (with_reducible rfl)
     | decide
     | (with_reducible contradiction)
     | (simp_all; done)
     | (exfalso
        simp only [UScalar.eq_equiv_bv_eq, UScalar.bv_and] at *
        simp_all; done)
     | (exfalso
        simp only [wide, ← BitVec.toNat_inj, BitVec.lt_def, BitVec.le_def, BitVec.toNat_setWidth, UScalar.bv_toNat, UScalar.eq_equiv, UScalar.lt_equiv, decide_eq_true_eq, not_and] at *
        first | (simp_all; done) | omega)))

/-- The `n` bytes from `q` on are the same in `u` as in `s`. -/
def Kept (s u : State) (q : Word) (n : Nat) : Prop :=
  ∀ d : Word, d.toNat < n → u.mem (q + d) = s.mem (q + d)

theorem Kept.word {s u : State} {q : Word} {n : Nat} (h : Kept s u q n) (o : Word) (ho : o.toNat + 4 ≤ n) :
    u.word (q + o) = s.word (q + o) := by
  unfold State.word
  simp only [BitVec.add_assoc]
  rw [h o (by omega), h (o + 1) (by bv_omega), h (o + 2) (by bv_omega), h (o + 3) (by bv_omega)]

/-- A word whose four bytes lie in the bytes kept. -/
theorem Kept.word_at {s u : State} {q : Word} {n : Nat} (h : Kept s u q n) (x : Word) (hx : (x - q).toNat + 4 ≤ n) :
    u.word x = s.word x := by
  have e := h.word (x - q) hx
  rwa [show q + (x - q) = x by bv_omega] at e

theorem Kept.mem_at {s u : State} {q : Word} {n : Nat} (h : Kept s u q n) (x : Word) (hx : (x - q).toNat < n) :
    u.mem x = s.mem x := by
  have e := h (x - q) hx
  rwa [show q + (x - q) = x by bv_omega] at e

theorem Kept.of_eq {s u : State} {q q' : Word} {n : Nat} (h : Kept s u q n) (e : q' = q) : Kept s u q' n := by
  subst e; exact h

end MC.Find
