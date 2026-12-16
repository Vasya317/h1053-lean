module

import PublicationFormalization.H1053.SmallGeneralFactorsManuscript
import Lean.Elab.Tactic

open Lean Meta Elab Term Command
open PublicationFormalization.H1053
open scoped BigOperators

universe k

private def statement (limit : Nat) : Prop :=
  ∀ {K ι : Type k}
    [Field K] [CharZero K] [Infinite K] [Fintype ι]
    (cs : List Nat) (_ : ∀ c ∈ cs, 1 ≤ c) (b : ι → Nat)
    (B : Nat) (_ : B ≤ limit) (_ : 2 * B < cs.sum) (_ : ∀ i, b i ≤ B),
    F06MixedHilbertSumFormula K cs b ∧
      (let d := f06JointDegrees cs b
       let cap := f06WideCap cs.length (cs.sum + 1)
       let Q := f06BaselinePolynomial cs * (1 - ∑ i : ι, Polynomial.X ^ (cs.sum - b i))
       ∃ p : MvPolynomial (F06CoefficientIndex cap d) K,
         (∃ x, MvPolynomial.eval x p ≠ 0) ∧ ∀ y, MvPolynomial.eval y p ≠ 0 →
           let G := f06FamilyFromCoefficients cap d y
           let J := Ideal.span (Set.range G)
           RingTheory.Sequence.IsRegular (MvPolynomial (Fin cs.length) K) (List.ofFn (G ∘ Sum.inl)) ∧
           ∀ T, Module.finrank K (F06IdealLayerQuotient J T) =
             if ∀ j : Fin (T + 1), 0 < Q.coeff j then (Q.coeff T).toNat else 0)

run_cmd liftTermElabM do
  let published ← mkConstWithFreshMVarLevels ``h1053SmallGeneralFactors_manuscript
  let publishedType ← inferType published
  let correct ← mkConstWithFreshMVarLevels ``statement
  unless ← withTransparency .all (isDefEq publishedType (mkApp correct (mkNatLit 4))) do
    throwError "The width-four statement does not match the archived Lean type."
  let widened ← mkConstWithFreshMVarLevels ``statement
  if ← withTransparency .all (isDefEq publishedType (mkApp widened (mkNatLit 5))) then
    throwError "The deliberately widened bound was accepted."
  logInfo "PASS: exact archived type matches width four. The width-five statement is rejected."
