import Aeneas

/-!
# Lists

Facts about lists that the proofs of loops share.
-/

namespace DeRTOS.Proofs

/-- A condition holds for one more entry if it holds for those before and
for that entry. -/
theorem forall_take_succ {α : Type} {P : α → Prop} {l : List α} {i : Nat} (hlt : i < l.length) :
    (∀ x ∈ l.take (i + 1), P x) ↔ (∀ x ∈ l.take i, P x) ∧ P l[i] := by
  rw [List.take_succ_eq_append_getElem hlt]
  constructor
  · intro h
    exact ⟨fun x hx => h x (List.mem_append_left _ hx),
      h _ (List.mem_append_right _ (List.mem_singleton_self _))⟩
  · rintro ⟨h1, h2⟩ x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h1 x hx
    · rw [List.mem_singleton.mp hx]
      exact h2

end DeRTOS.Proofs
