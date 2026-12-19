module

import PublicationFormalization.H1053.OneRelationMain
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open PublicationFormalization.H1053
open scoped BigOperators

namespace H1053Consumer

attribute [local instance] MvPolynomial.gradedAlgebra

private def oneRelationOffset : Bool → ℕ
  | false => 4
  | true => 3

local notation "P" => MvPolynomial (Fin 3) ℚ
local notation "H" => MvPolynomial.homogeneousSubmodule (Fin 3) ℚ

/-- Apply Theorem 9.5 to the nonreduced cubic window and late degrees 6 and 7.
The dimensions, cubic window and socle data are supplied as hypotheses. -/
theorem oneRelationDegree8 (J : Ideal P) (hJ : J.IsHomogeneous H)
    [FiniteDimensional ℚ (P ⧸ J)]
    (hWindow : ∀ (u : ℕ), u ≤ 4 → ∀ p : P, p.IsHomogeneous u →
      (p ∈ J ↔ MvPolynomial.X (0 : Fin 3) ^ 3 ∣ p))
    (hAnn : ∀ x : P ⧸ J, (∀ j, x * Ideal.Quotient.mk J (MvPolynomial.X j) = 0) →
      x ∈ h1053ImageLayer (Ideal.Quotient.mkₐ ℚ J) 10)
    (hTop : Module.finrank ℚ (h1053ImageLayer (Ideal.Quotient.mkₐ ℚ J) 10) = 1)
    (h₁ : Module.finrank ℚ (F06IdealLayerQuotient J 1) = 3)
    (h₂ : Module.finrank ℚ (F06IdealLayerQuotient J 2) = 6)
    (h₈ : Module.finrank ℚ (F06IdealLayerQuotient J 8) = 6) :
    ∃ g : Bool → P, (∀ i, (g i).IsHomogeneous (10 - oneRelationOffset i)) ∧
      Module.finrank ℚ (F06IdealLayerQuotient (J ⊔ Ideal.span (Set.range g)) 8) = 0 := by
  classical
  let d := fun i : Bool => 10 - oneRelationOffset i
  let A := h1053ImageLayer (Ideal.Quotient.mkₐ ℚ J)
  let bas := fun i : Bool => Module.finBasis ℚ (A (d i))
  let H₀ := h1053WindowBaseSeries J 10
  let Q := H₀ * ∏ i : Bool, (1 - Polynomial.X ^ (d i))
  let f : P := MvPolynomial.X (0 : Fin 3) ^ 3
  have hHomogeneous : f.IsHomogeneous 3 := MvPolynomial.isHomogeneous_X_pow (0 : Fin 3) 3
  have hNonzero : f ≠ 0 := pow_ne_zero 3 (MvPolynomial.X_ne_zero (0 : Fin 3))
  have hOffsets : ∀ i, oneRelationOffset i ≤ 3 + 1 := by
    intro i
    cases i <;> decide
  obtain ⟨U, _, ⟨z, hz⟩, hFormula⟩ := h1053OneRelation_manuscript J hJ f
    (by decide) 10 3 1 (by decide) (by decide) hHomogeneous hNonzero
    oneRelationOffset hOffsets hWindow hAnn hTop
  have hTwo : (Finset.univ : Finset Bool) = {false, true} := by
    ext i
    cases i <;> decide
  have hProd : (∏ i : Bool, (1 - (Polynomial.X : Polynomial ℤ) ^ d i)) =
      (1 - Polynomial.X ^ 6) * (1 - Polynomial.X ^ 7) := by
    rw [hTwo, Finset.prod_insert (by decide), Finset.prod_singleton]
    rfl
  have hExpand : Q = H₀ - H₀ * Polynomial.X ^ 6 - H₀ * Polynomial.X ^ 7 + H₀ * Polynomial.X ^ 13 := by
    change (H₀ * ∏ i : Bool, (1 - Polynomial.X ^ d i)) = _
    rw [hProd, show (Polynomial.X : Polynomial ℤ) ^ 13 = Polynomial.X ^ 6 * Polynomial.X ^ 7
      from pow_add Polynomial.X 6 7]
    ring
  have hQ : Q.coeff 8 = -3 := by
    have six : (H₀ * Polynomial.X ^ 6).coeff 8 = H₀.coeff 2 := Polynomial.coeff_mul_X_pow H₀ 6 2
    have seven : (H₀ * Polynomial.X ^ 7).coeff 8 = H₀.coeff 1 := Polynomial.coeff_mul_X_pow H₀ 7 1
    rw [hExpand, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_sub]
    rw [six, seven, Polynomial.coeff_mul_X_pow']
    norm_num [H₀, h1053WindowBaseSeries_coeff J hJ 10 hAnn, h₁, h₂, h₈]
  have hNonpositive : ¬ (∀ k : Fin (8 + 1), 0 < Q.coeff k) := by
    intro positive
    have hLast := positive ⟨8, by decide⟩
    change 0 < Q.coeff 8 at hLast
    omega
  refine ⟨h1053LateFamilyFromCoordinates J d bas z, ?_, ?_⟩
  · exact h1053LateFamilyFromCoordinates_homogeneous J d bas z
  · have hResult := hFormula z hz 8
    change _ = (if ∀ k : Fin (8 + 1), 0 < Q.coeff k then (Q.coeff 8).toNat else 0) at hResult
    rwa [ite_eq_right hNonpositive] at hResult

#print axioms oneRelationDegree8

end H1053Consumer
