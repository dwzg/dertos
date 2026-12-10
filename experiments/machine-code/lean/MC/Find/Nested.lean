import MC.Find.Loop

/-!
# A loop of the machine inside a round of another

A round of the model that calls a loop of the model is matched in three
steps: the machine goes to the first instruction of its inner loop; the
theorem of that loop takes it behind the loop; from there the round goes
on. What makes the steps fit is said here once: what is left of a round
may be shown from any state that the machine gets to, and a state that a
loop without stores leaves is the state it began in with some registers
written.
-/

open Aeneas Aeneas.Std Result ControlFlow MC

namespace MC.Find

/-- What is left of a round may be shown from a state that the machine
gets to. -/
theorem returns_from {α β : Type} {R : α → State → Prop} {Q : β → State → Prop} {s : State}
    {P : State → Prop} {m : Result (ControlFlow α β)} (l : Leads s P)
    (h : ∀ u, P u → Gen.Returns m (Goes R Q u)) : Gen.Returns m (Goes R Q s) := by
  obtain ⟨n, t, hn, ht⟩ := l
  refine (h t ht).imp fun c hc => ?_
  cases c <;> exact Leads.then ⟨n, t, hn, rfl⟩ (fun u hu => hu ▸ hc)

/-- A round that begins with a loop of the model, from the first
instruction of the machine's loop for it: the theorem of that loop, and
what is left of the round from every state behind the loop. -/
theorem returns_through {α β γ : Type} {R : α → State → Prop} {Q : β → State → Prop} {s : State}
    {P : γ → State → Prop} {m : Result γ} {k : γ → Result (ControlFlow α β)}
    (hm : Gen.Returns m fun b => Leads s (P b))
    (hk : ∀ b u, P b u → Gen.Returns (k b) (Goes R Q u)) :
    Gen.Returns (Std.bind m k) (Goes R Q s) :=
  Gen.Returns.bind hm fun b hb => returns_from hb (hk b)

end MC.Find
