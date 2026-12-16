module

import PublicationFormalization.H1053.ConditionalTwoSharedOpenR5
import PublicationFormalization.H1053.MixedB9ReadOnlyStatement
import Lean.Elab.Tactic

open Lean Meta Elab Term Command
open PublicationFormalization.H1053

private def mixedStatement (limit : Nat) : Prop :=
  ∀ (K I : Type*) [Field K] [CharZero K] [Fintype I],
    ∀ (squares cubics : Nat) (b : I → Nat) (B : Nat),
      2 * B < 2 * cubics + squares → (∀ i, b i ≤ B) → B ≤ limit →
      let cs := List.replicate cubics 2 ++ List.replicate squares 1
      F06MixedHilbertSumFormula K cs b

run_cmd liftTermElabM do
  let published ← mkConstWithFreshMVarLevels ``MixedB9Statement
  let correct ← mkConstWithFreshMVarLevels ``mixedStatement
  unless ← withTransparency .all (isDefEq published (mkApp correct (mkNatLit 9))) do
    throwError "The width-nine statement does not match the archive."
  let widened ← mkConstWithFreshMVarLevels ``mixedStatement
  if ← withTransparency .all (isDefEq published (mkApp widened (mkNatLit 10))) then
    throwError "The deliberately widened mixed bound was accepted."
  logInfo "PASS: Theorem 1.2 has width nine. The width-ten statement is rejected."

run_cmd liftTermElabM do
  let theoremType ← inferType (← mkConstWithFreshMVarLevels ``h1053TwoLateManuscript_both_ranks_coefficient_open)
  forallTelescope theoremType fun _ conclusion => do
    unless conclusion.isAppOf ``H1053HasTwoLateSharedOpen do
      throwError "Theorem 9.11 did not end in a shared rank open."
    let args := conclusion.getAppArgs
    let rankIndex := args.size - 2
    let wrongRank ← mkAppM ``Nat.succ #[args[rankIndex]!]
    let altered := mkAppN conclusion.getAppFn (args.set! rankIndex wrongRank)
    if ← withTransparency .reducible (isDefEq conclusion altered) then
      throwError "The deliberately shifted joint rank was accepted."
  logInfo "PASS: Theorem 9.11 rejects a joint rank increased by one."

run_cmd liftTermElabM do
  let theoremType ← inferType (← mkConstWithFreshMVarLevels ``h1053TwoLatePairedManuscript)
  forallTelescope theoremType fun args _ => do
    let some premise ← args.toList.findM? (fun arg => do
      return (← arg.fvarId!.getDecl).userName == `hHilbert)
      | throwError "Corollary 9.12 did not expose a Hilbert-function equality."
    let equality ← inferType premise
    forallBoundedTelescope equality (some 1) fun degrees body => do
      let atDegreeZero := body.replaceFVar degrees[0]! (mkNatLit 0)
      if ← withTransparency .reducible (isDefEq equality atDegreeZero) then
        throwError "Equality at a single degree was accepted as full Hilbert agreement."
  logInfo "PASS: Corollary 9.12 rejects replacing full Hilbert agreement with equality at degree zero."
