import MC.Gen.Returns

/-!
# From the models' numbers to words

A model computes with numbers that are checked: an addition returns a value
or fails. Code computes with words. The lemmas here say, for each operation
of a model, which word the value is if there is one.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace MC.Gen

theorem ok_ne_div {x : α} : (ok x : Result α) ≠ div := by
  intro h; have := congrArg Result.match h; simp at this

theorem ok_ne_vis {x : α} {e k} : (ok x : Result α) ≠ .vis e k := by
  intro h; have := congrArg Result.match h; simp at this

/-- `Returns`, written out. -/
theorem Returns.iff {m : Result α} {p : α → Prop} : Returns m p ↔ ∀ r, m = ok r → p r := by
  refine ⟨fun h r hm => h.of_ok hm, fun h => ?_⟩
  cases m with
  | ret x => exact Returns.ok_iff.mpr (h x rfl)
  | div => exact Returns.div
  | vis e k => exact Returns.vis

/-- A model that returns a value after another has returned one. -/
theorem bind_eq_ok {m : Result α} {k : α → Result β} {r : β} (h : Std.bind m k = ok r) :
    ∃ a, m = ok a ∧ k a = ok r := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | div => simp at h
  | vis e k' => simp at h

theorem add_ok {ty} {x y z : IScalar ty} (h : x + y = ok z) : z.bv = x.bv + y.bv := by
  have := IScalar.add_equiv x y
  rw [h] at this
  simpa using this.2.2

theorem shr_ok {ty tys} {x z : UScalar ty} {y : IScalar tys} (h : x >>> y = ok z) :
    z.bv = x.bv >>> y.toNat := by
  have : x >>> y = UScalar.shiftRight_IScalar x y := rfl
  rw [this] at h
  unfold UScalar.shiftRight_IScalar UScalar.shiftRight at h
  split at h
  · split at h
    · cases Result.ok_injective h; rfl
    · exact absurd h.symm (by rw [Result.fail_eq_vis]; exact ok_ne_vis)
  · exact absurd h.symm (by rw [Result.fail_eq_vis]; exact ok_ne_vis)

theorem lt_slt {ty} (x y : IScalar ty) : x < y ↔ x.bv.slt y.bv = true := by
  rw [IScalar.lt_equiv, BitVec.slt_iff_toInt_lt]
  rfl

theorem index_ok {α : Type} {v : Slice α} {i : Usize} {x : α} (h : Slice.index_usize v i = ok x) :
    ∃ hi : i.val < v.val.length, x = v.val[i.val] := by
  unfold Slice.index_usize at h
  split at h
  · exact absurd h.symm (by rw [Result.fail_eq_vis]; exact ok_ne_vis)
  · rename_i y hy
    cases Result.ok_injective h
    have : v.val[i.val]? = some x := hy
    obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp this
    exact ⟨hi, hx.symm⟩

theorem index_mut_ok {α : Type} {v : Slice α} {i : Usize} {r : α × (α → Slice α)}
    (h : Slice.index_mut_usize v i = ok r) :
    ∃ hi : i.val < v.val.length, r.1 = v.val[i.val] ∧ r.2 = Slice.set v i := by
  unfold Slice.index_mut_usize at h
  obtain ⟨x, hx, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hi, hx⟩ := index_ok hx
  exact ⟨hi, hx, rfl⟩

theorem add_returns {ty} (x y : IScalar ty) : Returns (x + y) fun z => z.bv = x.bv + y.bv :=
  Returns.iff.mpr fun _ h => add_ok h

theorem shr_returns {ty tys} (x : UScalar ty) (y : IScalar tys) :
    Returns (x >>> y) fun z => z.bv = x.bv >>> y.toNat :=
  Returns.iff.mpr fun _ h => shr_ok h

theorem Returns.ite {c : Prop} [Decidable c] {a b : Result α} {p : α → Prop}
    (ha : c → Returns a p) (hb : ¬ c → Returns b p) : Returns (if c then a else b) p := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

theorem bind_ite {c : Prop} [Decidable c] (a b : Result α) (k : α → Result β) :
    Std.bind (if c then a else b) k = if c then (do let x ← a; k x) else (do let x ← b; k x) := by
  split <;> rfl

/-- Follows a model step by step: after it, what is left to show is what
holds where the model returns a value, with what each of its operations
says about that value as hypotheses. -/
syntax "follow" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| follow [$ls,*]) => `(tactic|
    (simp only [lift, bind_ok, bind_assoc_eq, bind_ite, $ls,*]
     repeat' first
      | simp only [bind_ok, bind_assoc_eq, Std.bind_assoc, bind_ite]
      | refine Returns.ite (fun _ => ?_) (fun _ => ?_)
      | refine Returns.bind (add_returns _ _) (fun _ _ => ?_)
      | refine Returns.bind (shr_returns _ _) (fun _ _ => ?_)
      | refine Returns.ok_iff.mpr ?_))

/-- Two loops that go round together: a model's, and one on other states.
If every round of the model that returns a value is matched by a round of
the other that keeps `R` or ends in `Q`, then where the model's loop returns
a value, the other loop returns one that `Q` ties to it. -/
theorem loop_sim {α β σ : Type} (mbody : α → Result (ControlFlow α β))
    (cbody : σ → Result (ControlFlow σ σ)) (R : α → σ → Prop) (Q : β → σ → Prop)
    (round : ∀ x s, R x s → ∀ c, mbody x = ok c → match c with
      | .cont y => ∃ t, cbody s = ok (cont t) ∧ R y t
      | .done r => ∃ t, cbody s = ok (done t) ∧ Q r t) :
    ∀ x s r, R x s → loop mbody x = ok r → ∃ t, loop cbody s = ok t ∧ Q r t := by
  intro x s r hR hx
  have all : ∀ x s, R x s → Returns (loop mbody x) fun r => ∃ t, loop cbody s = ok t ∧ Q r t := by
    refine loop.fixpoint_induct mbody
      (fun f => ∀ x s, R x s → Returns (f x) fun r => ∃ t, loop cbody s = ok t ∧ Q r t) ?_ ?_
    · exact Lean.Order.admissible_pi _ fun x => Lean.Order.admissible_pi _ fun s =>
        Lean.Order.admissible_pi _ fun _ =>
          Lean.Order.admissible_apply (fun _ m => Returns m _) x (Returns.admissible _)
    · intro f ih x s hR
      refine Returns.bind (Returns.iff.mpr fun c hc => round x s hR c hc) fun c hc => ?_
      cases c with
      | cont y =>
        obtain ⟨t, ht, hR'⟩ := hc
        refine (ih y t hR').imp fun r ⟨u, hu, hQ⟩ => ⟨u, ?_, hQ⟩
        rw [loop.eq_1, ht]
        simpa using hu
      | done r =>
        obtain ⟨t, ht, hQ⟩ := hc
        refine Returns.ok_iff.mpr ⟨t, ?_, hQ⟩
        rw [loop.eq_1, ht]
        simp
  exact (all x s hR).of_ok hx

#print axioms loop_sim

/-- `loop_sim`, with the rounds stated by `Returns`. -/
theorem loop_follows {α β σ : Type} (mbody : α → Result (ControlFlow α β))
    (cbody : σ → Result (ControlFlow σ σ)) (R : α → σ → Prop) (Q : β → σ → Prop)
    (round : ∀ x s, R x s → Returns (mbody x) fun c => match c with
      | .cont y => ∃ t, cbody s = ok (cont t) ∧ R y t
      | .done r => ∃ t, cbody s = ok (done t) ∧ Q r t) :
    ∀ x s r, R x s → loop mbody x = ok r → ∃ t, loop cbody s = ok t ∧ Q r t :=
  loop_sim mbody cbody R Q fun x s h _ hc => (round x s h).of_ok hc

end MC.Gen
