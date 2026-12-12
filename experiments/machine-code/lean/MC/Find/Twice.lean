import MC.Find.Chain

/-!
# A value kept twice

The kernel keeps some of its state twice: a value and its mirror, every
bit inverted (`dertos_kernel::twice`, ADR 0024). Reading it compares the
two and gives the value, or halts the system if the two do not fit any
more (`Kernel::read`). What a reading of the machine asks of the two
words is said here once.
-/

open MC

namespace MC.Find

/-- Two words whose exclusive or is all ones: the one is the other,
inverted. -/
theorem mirror_iff {a b : Word} : b ^^^ a = 4294967295#32 ↔ b = ~~~a := by
  constructor
  · intro h
    have e : b = (b ^^^ a) ^^^ a := by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    rw [e, h, BitVec.xor_comm, State.flipped]
  · intro h
    rw [h, BitVec.xor_comm, ← State.flipped, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- Two words whose conjunction is all ones are all ones each. -/
theorem and_ones {x y : Word} : x &&& y = 4294967295#32 ↔ x = 4294967295#32 ∧ y = 4294967295#32 := by
  have e : (4294967295#32 : Word) = BitVec.allOnes 32 := by decide
  rw [e]
  constructor
  · intro h
    constructor <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi
                     have := congrArg (fun v => BitVec.getLsbD v i) h
                     simp only [BitVec.getLsbD_and, BitVec.getLsbD_allOnes, hi, decide_true,
                       Bool.and_eq_true] at this ⊢
                     first | exact this.1 | exact this.2)
  · rintro ⟨rfl, rfl⟩
    exact BitVec.and_self

/-- A number kept in a word, where one value of the word means none
(`(x != IDLE).then_some(x)`). -/
def OrNone (none : Word) (w : Word) : Option Aeneas.Std.Usize → Prop
  | .none => w = none
  | .some x => w ≠ none ∧ w.toNat = x.val

end MC.Find
