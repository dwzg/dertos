import MC.Gen.Returns

/-!
# A theorem of the machine code and a specification of the source

A theorem of the machine code says: where the model returns a value, the
machine has it. A specification that is proven of the source says: the
model returns a value, and this holds of it. Together: the model returns
a value of which the specification holds and which the machine has. That
is said here once, for every function.
-/

open Aeneas Aeneas.Std Result Aeneas.Data.Coinductive

namespace MC.Find

section
unseal Result

/-- A model of which a specification holds returns a value. -/
theorem returned {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) : ∃ r, m = ok r ∧ p r := by
  cases m using ITree.cases with
  | ret v => exact ⟨v, rfl, (WP.spec_ok v).mp h⟩
  | div => exact (WP.spec_div.mp h).elim
  | vis e k => exact ((WP.spec_vis e k).mp h).elim

end

/-- The specification and the machine's result, of one value. -/
theorem meets {α : Type} {m : Result α} {p q : α → Prop} (hs : WP.spec m p) (hr : Gen.Returns m q) :
    WP.spec m fun r => p r ∧ q r := by
  obtain ⟨r, rfl, hp⟩ := returned hs
  exact (WP.spec_ok r).mpr ⟨hp, Gen.Returns.ok_iff.mp hr⟩

#print axioms meets

end MC.Find
