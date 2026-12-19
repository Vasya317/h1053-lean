module

import PublicationFormalization.H1053.RegularWindowSeries

open PublicationFormalization.H1053
open scoped BigOperators

namespace H1053Consumer

local notation "R" => MvPolynomial (Fin 10) ℚ
local notation "H" => MvPolynomial.homogeneousSubmodule (Fin 10) ℚ
local notation "A(" J ")" => h1053ImageLayer (Ideal.Quotient.mkₐ ℚ J)
attribute [local instance] MvPolynomial.gradedAlgebra

private def offsets : Bool → ℕ := fun i => if i then 5 else 6
private def degrees : Bool → ℕ := fun i => 54 - offsets i

/-- The regular window gives dimension 648 in degree 50 for offsets 6
and 5. The base has socle degree 54. The input includes agreement through degree six with two degree-four regular generators,
the three relevant Hilbert dimensions, and positivity through degree 50. -/
theorem regularWindowDegree50 (J : Ideal R) (homogeneous : J.IsHomogeneous H)
    [FiniteDimensional ℚ (R ⧸ J)]
    (G : Fin 2 → R) (generatorDegrees : ∀ i, (G i).IsHomogeneous 4)
    (regular : RingTheory.Sequence.IsRegular R (List.ofFn G))
    (agreement : ∀ t ≤ 6, F06IdealLayer J t = F06IdealLayer (Ideal.span (Set.range G)) t)
    (socle : ∀ x : R ⧸ J, (∀ j, x * Ideal.Quotient.mk J (MvPolynomial.X j) = 0) → x ∈ A(J) 54)
    (top : Module.finrank ℚ (A(J) 54) = 1)
    (first : Module.finrank ℚ (F06IdealLayerQuotient J 1) = 10)
    (second : Module.finrank ℚ (F06IdealLayerQuotient J 2) = 55)
    (target : Module.finrank ℚ (F06IdealLayerQuotient J 50) = 713)
    (positive : ∀ k : Fin 51, 0 < (h1053WindowBaseSeries J 54 *
      (1-Polynomial.X^48) * (1-Polynomial.X^49)).coeff k) :
    ∃ forms : Bool → R, (∀ i, (forms i).IsHomogeneous (degrees i)) ∧
      Module.finrank ℚ (F06IdealLayerQuotient (J ⊔ Ideal.span (Set.range forms)) 50) = 648 := by
  classical
  let base := h1053WindowBaseSeries J 54
  let Q := base * (1-Polynomial.X^48) * (1-Polynomial.X^49)
  have allPositive : ∀ k : Fin 51, 0 < Q.coeff k := positive
  have offsetBound : ∀ i, offsets i ≤ 4 + 2 := by
    intro i
    cases i <;> decide
  obtain ⟨_, _, ⟨z, hz⟩, formula⟩ := h1053RegularWindow_manuscript J homogeneous G 54 4 2
    (by decide) (by decide) (by decide) (by decide) offsets offsetBound generatorDegrees regular agreement socle top
  let basis := fun i => Module.finBasis ℚ (A(J) (degrees i))
  let forms := h1053LateFamilyFromCoordinates J degrees basis z
  have two : (Finset.univ : Finset Bool) = {false, true} := by
    ext i
    cases i <;> decide
  have product : (∏ i : Bool, (1 - (Polynomial.X : Polynomial ℤ) ^ degrees i)) =
      (1-Polynomial.X^48) * (1-Polynomial.X^49) := by
    rw [two, Finset.prod_insert (by decide), Finset.prod_singleton]
    rfl
  have expand : Q = base - base * Polynomial.X^48 - base * Polynomial.X^49 + base * Polynomial.X^97 := by
    change (base * (1-Polynomial.X^48) * (1-Polynomial.X^49)) = _
    rw [show (Polynomial.X : Polynomial ℤ)^97 = Polynomial.X^48 * Polynomial.X^49
      from pow_add Polynomial.X 48 49]
    ring
  have coefficient : Q.coeff 50 = 648 := by
    have at48 : (base * Polynomial.X^48).coeff 50 = base.coeff 2 := Polynomial.coeff_mul_X_pow base 48 2
    have at49 : (base * Polynomial.X^49).coeff 50 = base.coeff 1 := Polynomial.coeff_mul_X_pow base 49 1
    rw [expand, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_sub, at48, at49,
      Polynomial.coeff_mul_X_pow']
    norm_num [base, h1053WindowBaseSeries_coeff J homogeneous 54 socle, first, second, target]
  refine ⟨forms, h1053LateFamilyFromCoordinates_homogeneous J degrees basis z, ?_⟩
  have evaluated := formula z hz 50
  change _ = (if ∀ k : Fin 51, 0 < (base * ∏ i : Bool, (1-Polynomial.X^(degrees i))).coeff k
    then ((base * ∏ i : Bool, (1-Polynomial.X^(degrees i))).coeff 50).toNat else 0) at evaluated
  rw [product, ← mul_assoc] at evaluated
  change Module.finrank ℚ (F06IdealLayerQuotient (J ⊔ Ideal.span (Set.range forms)) 50) =
    (if ∀ k : Fin 51, 0 < Q.coeff k then (Q.coeff 50).toNat else 0) at evaluated
  simpa [allPositive, coefficient] using evaluated

#print axioms regularWindowDegree50

end H1053Consumer
