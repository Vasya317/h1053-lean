module

import PublicationFormalization.H1053.MonomialVariableB
import Lean.Elab.Tactic

open Lean Meta Elab Term Command
open PublicationFormalization.H1053

universe k u

private def statement (weaker : Bool) : Prop :=
  ∀ {K : Type k} {ι : Type u} [Field K] [Infinite K] [CharZero K] [Fintype ι]
    (cs : List Nat) (b : ι → Nat) (B : Nat)
    (_ : ∀ a ∈ cs, 1 ≤ a) (_ : 3 ≤ B) (_ : ∀ i, b i ≤ B),
    (if weaker then B ^ 2 + 3 * B < 2 * cs.length + 3
      else B ^ 2 + 3 * B < 2 * cs.length + 1) →
    F06MixedHilbertSumFormula K cs b ∧ F06JointRegularHilbertFormula K cs b

-- B = 5 and n = 19 separate the published bound from the weakened bound.
example : (¬ ((5 : Nat) ^ 2 + 3 * 5 < 2 * 19 + 1)) ∧
    ((5 : Nat) ^ 2 + 3 * 5 < 2 * 19 + 3) := by decide

run_cmd liftTermElabM do
  let published ← mkConstWithFreshMVarLevels ``h1053MonomialVariableB_T1
  let publishedType ← inferType published
  let strict ← mkConstWithFreshMVarLevels ``statement
  unless ← withTransparency .all (isDefEq publishedType (mkApp strict (mkConst ``Bool.false))) do
    throwError "The strict statement does not match the archived Lean type."
  let weakened ← mkConstWithFreshMVarLevels ``statement
  if ← withTransparency .all (isDefEq publishedType (mkApp weakened (mkConst ``Bool.true))) then
    throwError "The deliberately weakened bound was accepted."
  logInfo "PASS: exact archived type matches. The weaker bound admitting B = 5, n = 19 is rejected."
