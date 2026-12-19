module

import PublicationFormalization.H1053.ProfileThreeSeries

open PublicationFormalization.H1053
open scoped BigOperators

namespace H1053Consumer

local notation "R" => MvPolynomial (Fin 21) ℚ
local notation "H" => MvPolynomial.homogeneousSubmodule (Fin 21) ℚ
local notation "A(" J ")" => h1053ImageLayer (Ideal.Quotient.mkₐ ℚ J)
attribute [local instance] MvPolynomial.gradedAlgebra

private def offsets : Bool → ℕ := fun i => if i then 7 else 8
private def degrees : Bool → ℕ := fun i => 156 - offsets i

/-- The three-step profile gives dimension 51125 in degree 151 for offsets 8
and 7. The base has socle degree 156. The input includes the profile, the
three relevant Hilbert dimensions, and positivity through degree 151. -/
theorem threeStepDegree151 (J : Ideal R) (homogeneous : J.IsHomogeneous H)
    [FiniteDimensional ℚ (R ⧸ J)]
    (free : ∀ t < 5, F06IdealLayer J t = ⊥)
    (profile : ∀ j ≤ 3, Module.finrank ℚ (F06IdealLayer J (5+j)) = 3 * Nat.choose (21+j-1) j)
    (socle : ∀ x : R ⧸ J, (∀ j, x * Ideal.Quotient.mk J (MvPolynomial.X j) = 0) → x ∈ A(J) 156)
    (top : Module.finrank ℚ (A(J) 156) = 1)
    (first : Module.finrank ℚ (F06IdealLayerQuotient J 2) = 231)
    (second : Module.finrank ℚ (F06IdealLayerQuotient J 3) = 1771)
    (target : Module.finrank ℚ (F06IdealLayerQuotient J 151) = 53127)
    (positive : ∀ k : Fin 152, 0 < (h1053WindowBaseSeries J 156 *
      (1-Polynomial.X^148) * (1-Polynomial.X^149)).coeff k) :
    ∃ forms : Bool → R, (∀ i, (forms i).IsHomogeneous (degrees i)) ∧
      Module.finrank ℚ (F06IdealLayerQuotient (J ⊔ Ideal.span (Set.range forms)) 151) = 51125 := by
  classical
  let base := h1053WindowBaseSeries J 156
  let Q := base * (1-Polynomial.X^148) * (1-Polynomial.X^149)
  have allPositive : ∀ k : Fin 152, 0 < Q.coeff k := positive
  have offsetBound : ∀ i, offsets i ≤ 5 + 3 := by
    intro i
    cases i <;> decide
  obtain ⟨_, _, ⟨z, hz⟩, formula⟩ := h1053ProfileThree_manuscript J homogeneous (by decide) 156 5
    (by decide) (by decide) offsets offsetBound free profile socle top
  let basis := fun i => Module.finBasis ℚ (A(J) (degrees i))
  let forms := h1053LateFamilyFromCoordinates J degrees basis z
  have two : (Finset.univ : Finset Bool) = {false, true} := by
    ext i
    cases i <;> decide
  have product : (∏ i : Bool, (1 - (Polynomial.X : Polynomial ℤ) ^ degrees i)) =
      (1-Polynomial.X^148) * (1-Polynomial.X^149) := by
    rw [two, Finset.prod_insert (by decide), Finset.prod_singleton]
    rfl
  have expand : Q = base - base * Polynomial.X^148 - base * Polynomial.X^149 + base * Polynomial.X^297 := by
    change (base * (1-Polynomial.X^148) * (1-Polynomial.X^149)) = _
    rw [show (Polynomial.X : Polynomial ℤ)^297 = Polynomial.X^148 * Polynomial.X^149
      from pow_add Polynomial.X 148 149]
    ring
  have coefficient : Q.coeff 151 = 51125 := by
    have at148 : (base * Polynomial.X^148).coeff 151 = base.coeff 3 := Polynomial.coeff_mul_X_pow base 148 3
    have at149 : (base * Polynomial.X^149).coeff 151 = base.coeff 2 := Polynomial.coeff_mul_X_pow base 149 2
    rw [expand, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_sub, at148, at149,
      Polynomial.coeff_mul_X_pow']
    norm_num [base, h1053WindowBaseSeries_coeff J homogeneous 156 socle, first, second, target]
  refine ⟨forms, h1053LateFamilyFromCoordinates_homogeneous J degrees basis z, ?_⟩
  have evaluated := formula z hz 151
  change _ = (if ∀ k : Fin 152, 0 < (base * ∏ i : Bool, (1-Polynomial.X^(degrees i))).coeff k
    then ((base * ∏ i : Bool, (1-Polynomial.X^(degrees i))).coeff 151).toNat else 0) at evaluated
  rw [product, ← mul_assoc] at evaluated
  change Module.finrank ℚ (F06IdealLayerQuotient (J ⊔ Ideal.span (Set.range forms)) 151) =
    (if ∀ k : Fin 152, 0 < Q.coeff k then (Q.coeff 151).toNat else 0) at evaluated
  simpa [allPositive, coefficient] using evaluated

#print axioms threeStepDegree151

end H1053Consumer
