module

import PublicationFormalization.H1053.ProfileAlphaSeries

open PublicationFormalization.H1053
open scoped BigOperators

namespace H1053Consumer

local notation "R" => MvPolynomial (Fin 16) ℚ
local notation "H" => MvPolynomial.homogeneousSubmodule (Fin 16) ℚ
local notation "A(" J ")" => h1053ImageLayer (Ideal.Quotient.mkₐ ℚ J)
attribute [local instance] MvPolynomial.gradedAlgebra

private def offsets : Bool → ℕ := fun i => if i then 5 else 6
private def degrees : Bool → ℕ := fun i => 87 - offsets i

/-- The two-step profile gives dimension 3721 in degree 83 for offsets 6
and 5. The base has socle degree 87. The input includes the profile, the
three relevant Hilbert dimensions, and positivity through degree 83. -/
theorem twoStepDegree83 (J : Ideal R) (homogeneous : J.IsHomogeneous H)
    [FiniteDimensional ℚ (R ⧸ J)]
    (free : ∀ t < 4, F06IdealLayer J t = ⊥)
    (profile : ∀ j ≤ 2, Module.finrank ℚ (F06IdealLayer J (4+j)) = 3 * Nat.choose (16+j-1) j)
    (socle : ∀ x : R ⧸ J, (∀ j, x * Ideal.Quotient.mk J (MvPolynomial.X j) = 0) → x ∈ A(J) 87)
    (top : Module.finrank ℚ (A(J) 87) = 1)
    (first : Module.finrank ℚ (F06IdealLayerQuotient J 1) = 16)
    (second : Module.finrank ℚ (F06IdealLayerQuotient J 2) = 136)
    (target : Module.finrank ℚ (F06IdealLayerQuotient J 83) = 3873)
    (positive : ∀ k : Fin 84, 0 < (h1053WindowBaseSeries J 87 *
      (1-Polynomial.X^81) * (1-Polynomial.X^82)).coeff k) :
    ∃ forms : Bool → R, (∀ i, (forms i).IsHomogeneous (degrees i)) ∧
      Module.finrank ℚ (F06IdealLayerQuotient (J ⊔ Ideal.span (Set.range forms)) 83) = 3721 := by
  classical
  let base := h1053WindowBaseSeries J 87
  let Q := base * (1-Polynomial.X^81) * (1-Polynomial.X^82)
  have allPositive : ∀ k : Fin 84, 0 < Q.coeff k := positive
  have offsetBound : ∀ i, offsets i ≤ 4 + 2 := by
    intro i
    cases i <;> decide
  obtain ⟨_, _, ⟨z, hz⟩, formula⟩ := h1053ProfileAlpha_manuscript J homogeneous (by decide) 87 4
    (by decide) (by decide) offsets offsetBound free profile socle top
  let basis := fun i => Module.finBasis ℚ (A(J) (degrees i))
  let forms := h1053LateFamilyFromCoordinates J degrees basis z
  have two : (Finset.univ : Finset Bool) = {false, true} := by
    ext i
    cases i <;> decide
  have product : (∏ i : Bool, (1 - (Polynomial.X : Polynomial ℤ) ^ degrees i)) =
      (1-Polynomial.X^81) * (1-Polynomial.X^82) := by
    rw [two, Finset.prod_insert (by decide), Finset.prod_singleton]
    rfl
  have expand : Q = base - base * Polynomial.X^81 - base * Polynomial.X^82 + base * Polynomial.X^163 := by
    change (base * (1-Polynomial.X^81) * (1-Polynomial.X^82)) = _
    rw [show (Polynomial.X : Polynomial ℤ)^163 = Polynomial.X^81 * Polynomial.X^82
      from pow_add Polynomial.X 81 82]
    ring
  have coefficient : Q.coeff 83 = 3721 := by
    have at81 : (base * Polynomial.X^81).coeff 83 = base.coeff 2 := Polynomial.coeff_mul_X_pow base 81 2
    have at82 : (base * Polynomial.X^82).coeff 83 = base.coeff 1 := Polynomial.coeff_mul_X_pow base 82 1
    rw [expand, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_sub, at81, at82,
      Polynomial.coeff_mul_X_pow']
    norm_num [base, h1053WindowBaseSeries_coeff J homogeneous 87 socle, first, second, target]
  refine ⟨forms, h1053LateFamilyFromCoordinates_homogeneous J degrees basis z, ?_⟩
  have evaluated := formula z hz 83
  change _ = (if ∀ k : Fin 84, 0 < (base * ∏ i : Bool, (1-Polynomial.X^(degrees i))).coeff k
    then ((base * ∏ i : Bool, (1-Polynomial.X^(degrees i))).coeff 83).toNat else 0) at evaluated
  rw [product, ← mul_assoc] at evaluated
  change Module.finrank ℚ (F06IdealLayerQuotient (J ⊔ Ideal.span (Set.range forms)) 83) =
    (if ∀ k : Fin 84, 0 < Q.coeff k then (Q.coeff 83).toNat else 0) at evaluated
  simpa [allPositive, coefficient] using evaluated

#print axioms twoStepDegree83

end H1053Consumer
