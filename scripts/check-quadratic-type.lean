module

import PublicationFormalization.H1053.QuadLinearHilbertSeries
import Lean.Elab.Tactic

open Lean Meta Elab Term Command
open PublicationFormalization.H1053

universe k t

private def statement (weaker : Bool) : Prop :=
  ∀ {K : Type k} {I : Type t} [Field K] [CharZero K] [Infinite K] [Fintype I]
    (n B : Nat), (if weaker then 2 * B ≤ n else 2 * B < n) →
    ∀ (b : I → Nat), (∀ i, b i ≤ B) →
      F06MixedHilbertSumFormula K (List.replicate n 1) b ∧
        F06JointRegularHilbertFormula K (List.replicate n 1) b

example : (¬ (2 * 2 < (4 : Nat))) ∧ (2 * 2 ≤ (4 : Nat)) := by decide

run_cmd liftTermElabM do
  let published ← mkConstWithFreshMVarLevels ``h1053QuadraticFull
  let publishedType ← inferType published
  let strict ← mkConstWithFreshMVarLevels ``statement
  unless ← withTransparency .all (isDefEq publishedType (mkApp strict (mkConst ``Bool.false))) do
    throwError "The strict statement does not match the archived Lean type."
  let weakened ← mkConstWithFreshMVarLevels ``statement
  if ← withTransparency .all (isDefEq publishedType (mkApp weakened (mkConst ``Bool.true))) then
    throwError "The deliberately weakened bound was accepted."
  logInfo "PASS: exact archived type matches. The weaker bound admitting B = 2, n = 4 is rejected."
