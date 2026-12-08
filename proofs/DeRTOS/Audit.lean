import DeRTOS.Proofs.Budget
import DeRTOS.Proofs.Checksum
import DeRTOS.Proofs.Config
import DeRTOS.Proofs.Idle
import DeRTOS.Proofs.Kernel
import DeRTOS.Proofs.Lists
import DeRTOS.Proofs.Lms
import DeRTOS.Proofs.Sched
import DeRTOS.Proofs.Sha256
import DeRTOS.Proofs.Timer
import DeRTOS.Proofs.Update

/-!
# Axiom audit

Part of every build. It fails if any theorem declared in DeRTOS depends on
`sorry` or on any axiom other than the three standard axioms of Lean. Every
proof module must be imported above.
-/

open Lean Elab Command

namespace DeRTOS.Audit

/-- The axioms a DeRTOS theorem may depend on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether the constant `decl` is declared in a DeRTOS module. -/
def declaredInDeRTOS (env : Environment) (decl : Name) : Bool :=
  match env.getModuleIdxFor? decl with
  | some idx => (`DeRTOS).isPrefixOf env.header.moduleNames[idx.toNat]!
  | none => false

run_cmd do
  let env ← getEnv
  let theorems := env.constants.fold (init := #[]) fun found decl info =>
    if info matches .thmInfo _ && declaredInDeRTOS env decl then found.push decl else found
  if theorems.isEmpty then
    throwError "axiom audit: found no DeRTOS theorems; is a proof module missing from the imports?"
  for thm in theorems do
    for ax in ← collectAxioms thm do
      unless allowedAxioms.contains ax do
        throwError "axiom audit: {thm} depends on {ax}"
  logInfo m!"axiom audit: {theorems.size} theorems depend only on {allowedAxioms}"

end DeRTOS.Audit
