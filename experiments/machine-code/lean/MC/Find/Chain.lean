import MC.Find.Entered
import MC.Find.Meets

/-!
# One stretch of code after another

A function of the model that calls several functions with loops is a
chain of binds. The machine's code for it is the stretches of those
loops with code between them. What joins a stretch to what follows is
said here once.
-/

open Aeneas Aeneas.Std Result MC

namespace MC.Find

/-- A bind of the model: the machine gets to where the first part's
result is, and from every such state to the result of the rest. -/
theorem returns_then {γ β : Type} {s : State} {P : γ → State → Prop} {Q : β → State → Prop}
    {m : Result γ} {k : γ → Result β} (hm : Gen.Returns m fun b => Leads s (P b))
    (hk : ∀ b u, P b u → Gen.Returns (k b) fun r => Leads u (Q r)) :
    Gen.Returns (Std.bind m k) fun r => Leads s (Q r) :=
  Gen.Returns.bind hm fun b hb => returns_after hb (hk b)

/-- What is proven of the source holds of a value that the model returns. -/
theorem returns_of_spec {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) : Gen.Returns m p := by
  obtain ⟨r, rfl, hp⟩ := returned h
  exact Gen.Returns.ok_iff.mpr hp

theorem Wrote.get {rs : List Reg} {t u : State} (h : Wrote rs t u) {q : Reg} (hq : q ∉ rs) :
    u.get q = t.get q := by
  unfold State.get
  rw [h.2 q hq]

theorem Wrote.word {rs : List Reg} {t u : State} (h : Wrote rs t u) (a : Word) : u.word a = t.word a := by
  unfold State.word
  rw [h.1]

/-- Code that stores nothing has stored nothing outside any area. -/
theorem Wrote.inside {rs : List Reg} {t u : State} (h : Wrote rs t u) (a : Word) (n : Nat) :
    WroteIn rs a n t u :=
  ⟨fun x _ => by rw [h.1], h.2⟩

theorem WroteIn.wider {xs zs : List Reg} {a : Word} {n : Nat} {t u : State} (h : WroteIn xs a n t u)
    (hs : xs ⊆ zs) : WroteIn zs a n t u :=
  ⟨h.1, fun q hq => h.2 q fun m => hq (hs m)⟩

/-- Two stretches that store in the same area, one after the other. -/
theorem WroteIn.then {xs ys zs : List Reg} {a : Word} {n : Nat} {t u v : State} (h1 : WroteIn xs a n t u)
    (h2 : WroteIn ys a n u v) (ha : xs ⊆ zs) (hb : ys ⊆ zs) : WroteIn zs a n t v :=
  ⟨fun x hx => (h2.1 x hx).trans (h1.1 x hx), fun q hq =>
    (h2.2 q fun m => hq (hb m)).trans (h1.2 q fun m => hq (ha m))⟩

/-- A checked subtraction of the model that returns a value returns the
difference, and nothing was borrowed. -/
theorem sub_returns {ty} (x y : UScalar ty) :
    Gen.Returns (x - y) fun z => y.val ≤ x.val ∧ z.val = x.val - y.val := by
  refine Gen.Returns.iff.mpr fun z h => ?_
  have := UScalar.sub_equiv x y
  rw [h] at this
  have h1 := this.1
  have h2 := this.2.1
  exact ⟨h1, by omega⟩

/-- What a mask made of a comparison lets through: nothing, or all. -/
theorem pick_none (x : Word) : (1#32 + 4294967295#32) &&& x = 0#32 := by
  rw [show (1#32 + 4294967295#32 : Word) = 0#32 from rfl, BitVec.zero_and]

theorem pick_all (x : Word) : (0#32 + 4294967295#32) &&& x = x := by
  rw [show (0#32 + 4294967295#32 : Word) = BitVec.allOnes 32 from rfl, BitVec.allOnes_and]

end MC.Find
