import MC.Find.Loop
import MC.Find.Stored

/-!
# From the code before a loop to behind it

A theorem of a loop begins at the loop's first instruction. The code
before it puts the registers in place. What joins the two is said here
once: the registers that both wrote, and the model's result from where
the code before the loop begins.
-/

open Aeneas Aeneas.Std Result MC

namespace MC.Find

/-- What two stretches of code wrote, one after the other. -/
theorem Wrote.get {rs : List Reg} {t u : State} (h : Wrote rs t u) {q : Reg} (hq : q ∉ rs) :
    u.get q = t.get q := by
  unfold State.get
  rw [h.2 q hq]

theorem Wrote.word {rs : List Reg} {t u : State} (h : Wrote rs t u) (a : Word) : u.word a = t.word a := by
  unfold State.word
  rw [h.1]


theorem Wrote.then {xs ys zs : List Reg} {t u v : State} (h1 : Wrote xs t u) (h2 : Wrote ys u v)
    (ha : xs ⊆ zs) (hb : ys ⊆ zs) : Wrote zs t v :=
  ⟨h2.1.trans h1.1, fun q hq =>
    (h2.2 q fun m => hq (hb m)).trans (h1.2 q fun m => hq (ha m))⟩

/-- The same where the second stretch stores, in `n` bytes from `a`. -/
theorem WroteIn.after {xs ys zs : List Reg} {a : Word} {n : Nat} {t u v : State} (h1 : Wrote xs t u)
    (h2 : WroteIn ys a n u v) (ha : xs ⊆ zs) (hb : ys ⊆ zs) : WroteIn zs a n t v :=
  ⟨fun x hx => (h2.1 x hx).trans (by rw [h1.1]), fun q hq =>
    (h2.2 q fun m => hq (hb m)).trans (h1.2 q fun m => hq (ha m))⟩

/-- The machine gets to a state from which a result of the model is
reached: then it is reached from where the machine began. -/
theorem returns_after {β : Type} {s : State} {P : State → Prop} {Q : β → State → Prop} {m : Result β}
    (l : Leads s P) (h : ∀ u, P u → Gen.Returns m fun r => Leads u (Q r)) :
    Gen.Returns m fun r => Leads s (Q r) := by
  obtain ⟨n, t, hn, ht⟩ := l
  exact (h t ht).imp fun r hr => Leads.then ⟨n, t, hn, rfl⟩ (fun u hu => hu ▸ hr)

end MC.Find
