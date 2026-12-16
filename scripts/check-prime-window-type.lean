module

import PublicationFormalization.H1053.PrimeEarlyWindowManuscript
import Lean.Elab.Tactic

open Lean Meta Elab Term Command
open PublicationFormalization.H1053
open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra

universe k v
local notation "layer" => h1053ImageLayer

private def statement (K : Type k) [Field K] (m : Nat) (weaker : Bool) : Prop :=
  ∀ {L I E : Type v} [Field L] [Algebra K L] [Infinite K] [Fintype I] [Fintype E]
    (J P : Ideal (MvPolynomial (Fin m) K)) (_ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) K))
    [FiniteDimensional K (MvPolynomial (Fin m) K ⧸ J)] (N B : Nat) (_ : if weaker then 2 * B ≤ N else 2 * B < N)
    (b : I → Nat) (_ : ∀ i, b i≤B) (_ : P≤J)
    (_ : (P.map (MvPolynomial.map (algebraMap K L))).IsPrime)
    (_ : ∀ d≤B, ∀ f ∈ MvPolynomial.homogeneousSubmodule (Fin m) K d, f∈J → f∈P)
    (_ : ∀ x : MvPolynomial (Fin m) K ⧸ J, (∀ j, x*Ideal.Quotient.mk J (MvPolynomial.X j)=0) →
      x∈layer (Ideal.Quotient.mkₐ K J) N)
    (_ : Module.finrank K (layer (Ideal.Quotient.mkₐ K J) N)=1),
    let d := fun i => N-b i
    let A := layer (Ideal.Quotient.mkₐ K J)
    let bas := fun i => Module.finBasis K (A (d i))
    let Q := h1053WindowBaseSeries J N * ∏ i : I, (1-Polynomial.X^(d i))
    ∃ C : MvPolynomial (Σ i, Fin (Module.finrank K (A (d i)))) K,
      C≠0 ∧ (∃ z, MvPolynomial.eval z C≠0) ∧
      ∀ z, MvPolynomial.eval z C≠0 →
      ∀ (g : E → MvPolynomial (Fin m) K) (e : E → Nat), (∀ i, N<e i) →
      (∀ i, (g i).IsHomogeneous (e i)) → ∀ T,
        let R := Q*∏ i : E, (1-Polynomial.X^(e i))
        Module.finrank K (F06IdealLayerQuotient
          (J ⊔ Ideal.span (Set.range
            (Sum.elim (h1053LateFamilyFromCoordinates J d bas z) g))) T) =
          if ∀ j : Fin (T+1), 0<R.coeff j then (R.coeff T).toNat else 0

run_cmd liftTermElabM do
  let published ← mkConstWithFreshMVarLevels ``h1053GeometricallyPrimeWindow_manuscript
  let publishedType ← inferType published
  forallBoundedTelescope publishedType (some 3) fun base proposedType => do
    let strict ← mkConstWithFreshMVarLevels ``statement
    let strictType := mkAppN strict (base.push (mkConst ``Bool.false))
    unless ← withTransparency .all (isDefEq proposedType strictType) do
      throwError "The strict prime-window statement does not match the archived Lean type."
    let weaker ← mkConstWithFreshMVarLevels ``statement
    let weakerType := mkAppN weaker (base.push (mkConst ``Bool.true))
    if ← withTransparency .all (isDefEq proposedType weakerType) then
      throwError "The deliberately weakened socle bound was accepted."
  logInfo "PASS: exact archived prime-window type matched. The weakened socle bound is rejected."
