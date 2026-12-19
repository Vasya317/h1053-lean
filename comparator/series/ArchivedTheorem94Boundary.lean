module

import PublicationFormalization.H1053.FixedAvoidProductsManuscript
import Lean.Elab.Tactic

open Lean Meta Elab Term Command
open PublicationFormalization.H1053

example (edge : Nat) : edge ≤ edge ∧ ¬ edge < edge :=
  ⟨Nat.le_refl edge, Nat.lt_irrefl edge⟩

run_cmd liftTermElabM do
  let published := ``h1053FixedAvoidProducts_manuscript
  let theoremType ← inferType (← mkConstWithFreshMVarLevels published)
  forallTelescope theoremType fun parameters _ => do
    let some premise ← parameters.toList.findM? (fun p => do
      return (← p.fvarId!.getDecl).userName == `hN)
      | throwError "The archived theorem has no named socle bound."
    let strict ← inferType premise
    unless strict.isAppOf ``LT.lt do
      throwError "The archived socle bound is not strict."
    let arguments := strict.getAppArgs
    unless arguments.size == 4 do
      throwError "Unexpected arity of the strict inequality."
    let weakened ← mkAppM ``Nat.le #[arguments[2]!, arguments[3]!]
    if ← withTransparency .reducible (isDefEq strict weakened) then
      throwError "The weak socle bound was accepted as the exact archived hypothesis."
  logInfo "PASS: Theorem 9.4 rejects replacing its strict socle bound with a weak bound."
