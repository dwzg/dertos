import MC.Find.Chain

/-!
# What the theorems of `tools/onward.py` use

From where the kernel's entry goes on after its state was found
consistent, a walk passes calls and loops by their theorems and ends where
a copy of a function of the shell ends. On the way a `memcpy` copies a
table, and the statement says that the copy holds what was copied.
-/

open MC

namespace MC.Find

/-- Either way of a question: what follows if it holds, or what follows
if not. -/
theorem either {P A B : Prop} (hyes : P → A) (hno : ¬P → B) : A ∨ B := by
  by_cases h : P
  · exact Or.inl (hyes h)
  · exact Or.inr (hno h)

open Lean Elab Tactic Meta in
/-- Leaves out what a walk has learnt on its way: the values it named and
what decided its branches, facts without a name of their own. After a call
or a loop, what follows needs none of them, and `tidy` rewrites with every
fact and gives each to `bv_omega`, which with many of them does not end.
The name of what the statement says of the end stays. -/
elab "forget" : tactic => withMainContext do
  let goal ← getMainGoal
  let mut g := goal
  for d in (← getLCtx).decls.toList.reverse do
    let some d := d | continue
    if d.isImplementationDetail || !d.userName.hasMacroScopes then continue
    unless ← Meta.isProp d.type do continue
    -- `(fun u => …) = post`: the statement, under its name.
    if (← instantiateMVars d.type).isAppOfArity ``Eq 3 &&
        (← inferType ((← instantiateMVars d.type).getArg! 2)).isArrow then continue
    try g ← g.clear d.fvarId catch _ => pure ()
  replaceMainGoal [g]

open Lean Elab Tactic Meta in
/-- As `walkAll`, forgetting before every instruction: behind a call or a
loop the code compares wide numbers made of what the call or loop left,
which no fact decides, and with the values named on the way at hand every
comparison takes longer, until Lean runs out of memory. Constants stay in
the state as they are, and need no fact. -/
partial def walkForgetting (stops : List (BitVec 32)) (fuel : IO.Ref Nat) : TacticM Unit := do
  repeat
    let (_, _, pc) ← running
    if pc.any stops.contains then return
    if (← fuel.get) == 0 then throwError "the walk does not end"
    fuel.modify (· - 1)
    evalTactic (← `(tactic| forget))
    try evalTactic (← `(tactic| mstep)) catch _ => break
  let rest := (← getGoals).drop 1
  try evalTactic (← `(tactic| refine Leads.branch (fun _ => ?_) (fun _ => ?_))) catch _ => return
  let ways := (← getGoals).take ((← getGoals).length - rest.length)
  let mut reached := []
  for way in ways do
    setGoals [way]
    walkForgetting stops fuel
    reached := reached ++ (← getGoals)
  setGoals (reached ++ rest)

open Lean Elab Tactic Meta in
/-- `walk_all`, forgetting what decided nothing (`walkForgetting`). -/
elab "walk_forgetting " stops:term,+ : tactic => do
  let stops ← stops.getElems.toList.mapM fun a => do
    let some ⟨32, stop⟩ ← getBitVecValue? (← Term.elabTerm a (some (mkConst ``Word)))
      | throwError "the address is not a constant"
    pure stop
  walkForgetting stops (← IO.mkRef 1500)

/-- `WroteAll rs areas t u`, where `u` is `t` with areas patched and
registers set: those of `rs`, and areas of `areas`. -/
macro "wrote_all" : tactic =>
  `(tactic| (refine ⟨fun x hx => ?_, fun q hq => ?_⟩
             · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx
               simp only [State.jump_mem, State.set_mem]
               repeat rw [State.patch_mem, passed _ _ (by clear * - hx; bv_omega)]
             · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
               repeat (first
                 | rw [State.jump_reg]
                 | rw [State.patch_reg]
                 | rw [State.set_reg _ _ (by simp only [hq, ne_eq, not_false_eq_true])])))

/-- The bytes at `x` that a state's writes leave alone are as they were:
for a goal `∀ x, (x - b).toNat < n → u.mem x = s.mem x`, where `u` is `s`
with registers set, bytes stored and areas patched or copied. -/
macro "unmoved" : tactic =>
  `(tactic| (intro x hx
             simp only [State.jump_mem, State.set_mem]
             repeat (first
               | rw [State.put_mem_ne _ _ (by bv_omega)]
               | rw [State.copy_mem, passed _ _ (by bv_omega)]
               | rw [State.patch_mem, passed _ _ (by bv_omega)])))

end MC.Find
