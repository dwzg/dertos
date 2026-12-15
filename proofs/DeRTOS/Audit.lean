import DeRTOS.Proofs.Budget
import DeRTOS.Proofs.Checksum
import DeRTOS.Proofs.Config
import DeRTOS.Proofs.Hmac
import DeRTOS.Proofs.Idle
import DeRTOS.Proofs.Kernel
import DeRTOS.Proofs.Lists
import DeRTOS.Proofs.Lms
import DeRTOS.Proofs.Sched
import DeRTOS.Proofs.Sha256
import DeRTOS.Proofs.Timer
import DeRTOS.Proofs.Update
import DeRTOS.Proofs.Witness

/-!
# Audit

Part of every build. Every proof module must be imported above.

- **Axioms.** It fails if any theorem declared in DeRTOS depends on `sorry`
  or on any axiom other than the three standard axioms of Lean.
- **Specifications.** It fails if anything in `DeRTOS/Spec`, or a definition
  in `DeRTOS/Proofs`, which a theorem may be stated with, uses more of the
  generated code than its types. A specification that called a generated
  function would say that the code does what the code does.
-/

open Lean Elab Command

namespace DeRTOS.Audit

/-- The axioms a DeRTOS theorem may depend on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether the constant `decl` is declared in a module below `root`. -/
def declaredIn (env : Environment) (root decl : Name) : Bool :=
  match env.getModuleIdxFor? decl with
  | some idx => root.isPrefixOf env.header.moduleNames[idx.toNat]!
  | none => false

/-- Whether `decl` is a type or what Lean itself derives from one: a
constructor, a projection, a recursor or one of their helpers. A proof
counts too: the generated code has some of plain facts about numbers, and
a proof computes nothing. -/
def ofAType (env : Environment) (decl : Name) : Bool :=
  (match env.find? decl with
    | some (.inductInfo _) | some (.ctorInfo _) | some (.recInfo _) | some (.thmInfo _) => true
    | _ => false)
  || env.isProjectionFn decl || isAuxRecursor env decl || isNoConfusion env decl
  || (isCtorIdxCore? env decl).isSome

run_cmd do
  let env ← getEnv
  let theorems := env.constants.fold (init := #[]) fun found decl info =>
    if info matches .thmInfo _ && declaredIn env `DeRTOS decl then found.push decl else found
  if theorems.isEmpty then
    throwError "axiom audit: found no DeRTOS theorems; is a proof module missing from the imports?"
  for thm in theorems do
    for ax in ← collectAxioms thm do
      unless allowedAxioms.contains ax do
        throwError "axiom audit: {thm} depends on {ax}"
  logInfo m!"axiom audit: {theorems.size} theorems depend only on {allowedAxioms}"

run_cmd do
  let env ← getEnv
  let specified := env.constants.fold (init := #[]) fun found decl info =>
    if declaredIn env `DeRTOS.Spec decl ||
        (declaredIn env `DeRTOS.Proofs decl && !(info matches .thmInfo _) && !decl.isInternal) then
      found.push (decl, info)
    else found
  if specified.isEmpty then
    throwError "specification audit: found no specifications"
  for (decl, info) in specified do
    for used in info.getUsedConstantsAsSet do
      if declaredIn env `DeRTOS.Extracted used && !ofAType env used then
        throwError "specification audit: {decl} uses {used} of the generated code"
  logInfo m!"specification audit: {specified.size} declarations use only types of the generated code"

end DeRTOS.Audit
