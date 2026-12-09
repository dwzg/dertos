import Aeneas

/-!
# What holds of a value that a model returns

`Returns m p`: if the model `m` returns a value, `p` holds of it. Nothing is
said if the model fails or does not end. This is what generated code is proven
with: where the model returns a value, the bytes compute it. That the model
does return one is what the proofs about the source show.

The statement survives the induction over a loop of the model (`Returns.loop`),
so a loop of the code needs no measure of how long it runs.
-/

open Aeneas Aeneas.Std Result ControlFlow Lean.Order Aeneas.Data.Coinductive

namespace MC.Gen

section
unseal Result

/-- A model that fails is allowed anything. -/
@[reducible] def lenient : EffectWP RustEffect where
  State := Unit
  wp effect _ _ := match effect with | .fail _ => True

instance : EffectWP.Monotonic lenient where
  wp_monotonic _ := by intro s h; cases ‹RustEffect.I›; trivial

instance : EffectWP.Conjunctive lenient where
  wp_conj := by intro effect _ _ _ _; cases effect; trivial

/-- If `m` returns a value, `p` holds of it. -/
def Returns (m : Result α) (p : α → Prop) : Prop :=
  DWLP lenient m (fun value _ => p value) ()

theorem Returns.ok_iff {x : α} {p : α → Prop} : Returns (ok x) p ↔ p x := DWLP.ret_iff

theorem Returns.bind {m : Result α} {k : α → Result β} {p : α → Prop} {q : β → Prop}
    (hm : Returns m p) (hk : ∀ x, p x → Returns (k x) q) : Returns (Std.bind m k) q :=
  DWLP.bind (k := k) hm fun value _ => hk value

theorem Returns.div {p : α → Prop} : Returns (Result.div : Result α) p := DWLP.div

theorem Returns.vis {e k} {p : α → Prop} : Returns (Result.vis e k : Result α) p :=
  DWLP.vis (by cases e; trivial)

theorem Returns.imp {m : Result α} {p q : α → Prop} (h : Returns m p) (hpq : ∀ x, p x → q x) :
    Returns m q :=
  DWLP.mono h fun value _ => hpq value

theorem Returns.admissible (p : α → Prop) : admissible fun m : Result α => Returns m p :=
  DWLP.admissible lenient _ ()

end

/-- What `Returns` is for: of a model that is known to return `r`. -/
theorem Returns.of_ok {m : Result α} {p : α → Prop} {r : α} (h : Returns m p) (hm : m = ok r) : p r :=
  Returns.ok_iff.mp (hm ▸ h)

/-- A loop of the model: if every round keeps `inv` or ends in `post`, so
far as it returns, then the loop ends in `post`, so far as it returns. -/
theorem Returns.loop {α β : Type} (body : α → Result (ControlFlow α β)) (inv : α → Prop) (post : β → Prop)
    (round : ∀ x, inv x → Returns (body x) fun c => match c with
      | .cont y => inv y
      | .done r => post r) :
    ∀ x, inv x → Returns (loop body x) post := by
  refine loop.fixpoint_induct body (fun f => ∀ x, inv x → Returns (f x) post) ?_ ?_
  · exact admissible_pi _ fun x => admissible_pi _ fun _ =>
      admissible_apply (fun _ m => Returns m post) x (Returns.admissible post)
  · intro f ih x hx
    refine Returns.bind (round x hx) fun c hc => ?_
    cases c with
    | cont y => exact ih y hc
    | done r => exact Returns.ok_iff.mpr hc

#print axioms Returns.loop

end MC.Gen
