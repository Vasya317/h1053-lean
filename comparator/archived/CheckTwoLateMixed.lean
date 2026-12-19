module

import PublicationFormalization.H1053.ConditionalTwoPairedManuscript
import Lean.Elab.Tactic

open Lean Meta Elab Term Command
open PublicationFormalization.H1053

run_cmd liftTermElabM do
  let published := ``h1053TwoLateManuscript_rank_coefficient_open
  let theoremType ← inferType (← mkConstWithFreshMVarLevels published)
  forallTelescope theoremType fun _ conclusion => do
    unless conclusion.isAppOf ``H1053HasTwoLateRankCoefficientOpen do
      throwError "The mixed-rank declaration did not end in a joint coefficient open."
    let args := conclusion.getAppArgs
    let rankIndex := args.size - 2
    let shifted ← mkAppM ``Nat.succ #[args[rankIndex]!]
    let altered := mkAppN conclusion.getAppFn (args.set! rankIndex shifted)
    if ← withTransparency .reducible (isDefEq conclusion altered) then
      throwError "The deliberately shifted mixed rank was accepted."
  logInfo "PASS: the mixed-only Theorem 9.11 declaration rejects a rank increased by one."
