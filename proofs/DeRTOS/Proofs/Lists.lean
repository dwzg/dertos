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

/-- The invariant of a loop that rewrites a table in place: the first `i`
entries of `orig` have been changed by `f` in `cur`, and the rest are
untouched. -/
def MappedUpTo {α : Type} (f : α → α) (orig cur : List α) (i : Nat) : Prop :=
  ∀ j, cur[j]? = if j < i then orig[j]?.map f else orig[j]?

theorem MappedUpTo.start {α : Type} (f : α → α) (l : List α) : MappedUpTo f l l 0 := by
  simp [MappedUpTo]

theorem MappedUpTo.set {α : Type} {f : α → α} {orig cur : List α} {i : Nat} {t : α}
    (h : MappedUpTo f orig cur i) (ht : cur[i]? = some t) :
    MappedUpTo f orig (cur.set i (f t)) (i + 1) := by
  intro j
  have := h j
  have := h i
  grind

theorem MappedUpTo.same {α : Type} {f : α → α} {orig cur : List α} {i : Nat} {t : α}
    (h : MappedUpTo f orig cur i) (ht : cur[i]? = some t) (hf : f t = t) :
    MappedUpTo f orig cur (i + 1) := by
  intro j
  have := h j
  have := h i
  grind

theorem MappedUpTo.finish {α : Type} {f : α → α} {orig cur : List α} {i : Nat}
    (h : MappedUpTo f orig cur i) (hi : orig.length ≤ i) : cur = orig.map f := by
  apply List.ext_getElem?
  intro j
  have := h j
  grind

end DeRTOS.Proofs
