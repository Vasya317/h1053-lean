module

import PublicationFormalization.H1053.EarlyRelationSeries
import Mathlib.Tactic.NormNum

open PublicationFormalization.H1053
open scoped BigOperators

namespace H1053Consumer

attribute [local instance] MvPolynomial.gradedAlgebra

private def earlyOffset : Bool → ℕ
  | false => 5
  | true => 3

local notation "P" => MvPolynomial (Fin 5) ℚ
local notation "H" => MvPolynomial.homogeneousSubmodule (Fin 5) ℚ

/-- Apply Theorem 9.6 at the central layer in the five-variable example.
The dimensions are explicit hypotheses, with the values counted for the
degree `(3, 6, 6, 6, 6)` monomial complete intersection. -/
theorem earlyRelationDegree20 (J : Ideal P) (hJ : J.IsHomogeneous H)
    [FiniteDimensional ℚ (P ⧸ J)]
    (hAnn : ∀ x : P ⧸ J, (∀ j, x * Ideal.Quotient.mk J (MvPolynomial.X j) = 0) →
      x ∈ h1053ImageLayer (Ideal.Quotient.mkₐ ℚ J) 22)
    (hTop : Module.finrank ℚ (h1053ImageLayer (Ideal.Quotient.mkₐ ℚ J) 22) = 1)
    (h₀ : Module.finrank ℚ (F06IdealLayerQuotient J 0) = 1)
    (h₁ : Module.finrank ℚ (F06IdealLayerQuotient J 1) = 5)
    (h₂ : Module.finrank ℚ (F06IdealLayerQuotient J 2) = 15)
    (h₃ : Module.finrank ℚ (F06IdealLayerQuotient J 3) = 34)
    (h₄ : Module.finrank ℚ (F06IdealLayerQuotient J 4) = 65)
    (h₅ : Module.finrank ℚ (F06IdealLayerQuotient J 5) = 111)
    (h₂₀ : Module.finrank ℚ (F06IdealLayerQuotient J 20) = 15)
    (hI₅ : Module.finrank ℚ (F06IdealLayer J 5) = 15) :
    ∃ g : Bool → P, (∀ i, (g i).IsHomogeneous (22 - earlyOffset i)) ∧
      Module.finrank ℚ (F06IdealLayerQuotient (J ⊔ Ideal.span (Set.range g)) 20) = 0 := by
  classical
  let d := fun i : Bool => 22 - earlyOffset i
  let A := h1053ImageLayer (Ideal.Quotient.mkₐ ℚ J)
  let bas := fun i : Bool => Module.finBasis ℚ (A (d i))
  let H₀ := h1053WindowBaseSeries J 22
  let Q := H₀ * (1 - ∑ i : Bool, Polynomial.X ^ (d i))
  let h := fun u => Module.finrank ℚ (F06IdealLayerQuotient J u)
  have hUpper : ∀ u, 2 < u → u ≤ 5 →
      (∑ i : {i // u ≤ earlyOffset i}, h (earlyOffset i.val - u)) +
        Module.finrank ℚ (F06IdealLayer J 5) ≤ h u := by
    intro u hlo hhi
    have hu : u = 3 ∨ u = 4 ∨ u = 5 := by omega
    rcases hu with rfl | rfl | rfl
    · have hset : (Finset.univ : Finset {i // 3 ≤ earlyOffset i}) =
          {⟨false, by decide⟩, ⟨true, by decide⟩} := by
        ext i
        rcases i with ⟨i, hi⟩
        cases i <;> simp
      rw [hset, Finset.sum_insert (by decide), Finset.sum_singleton, hI₅]
      change h 2 + h 0 + 15 ≤ h 3
      norm_num [h, h₂, h₀, h₃]
    · have hset : (Finset.univ : Finset {i // 4 ≤ earlyOffset i}) = {⟨false, by decide⟩} := by
        ext i
        rcases i with ⟨i, hi⟩
        cases i
        · simp
        · norm_num [earlyOffset] at hi
      rw [hset, Finset.sum_singleton, hI₅]
      change h 1 + 15 ≤ h 4
      norm_num [h, h₁, h₄]
    · have hset : (Finset.univ : Finset {i // 5 ≤ earlyOffset i}) = {⟨false, by decide⟩} := by
        ext i
        rcases i with ⟨i, hi⟩
        cases i
        · simp
        · norm_num [earlyOffset] at hi
      rw [hset, Finset.sum_singleton, hI₅]
      change h 0 + 15 ≤ h 5
      norm_num [h, h₀, h₅]
  have hCentre : h 2 + Module.finrank ℚ (F06IdealLayer J 5) ≤ Nat.choose 7 3 := by
    rw [hI₅]
    change Module.finrank ℚ (F06IdealLayerQuotient J 2) + 15 ≤ Nat.choose 7 3
    rw [h₂]
    decide
  have hBound : ∀ i, earlyOffset i ≤ 5 := by intro i; cases i <;> decide
  obtain ⟨U, _, ⟨z, hz⟩, hFormula⟩ := h1053EarlyRelation_manuscript J hJ (0 : Fin 5) 22 5
    (by decide) earlyOffset hBound false rfl hUpper hCentre hAnn hTop
  have hTwo : (Finset.univ : Finset Bool) = {false, true} := by
    ext i
    cases i <;> decide
  have hSum : (∑ i : Bool, (Polynomial.X : Polynomial ℤ) ^ d i) =
      Polynomial.X ^ 17 + Polynomial.X ^ 19 := by
    rw [hTwo, Finset.sum_insert (by decide), Finset.sum_singleton]
    rfl
  have hQ : Q.coeff 20 = -24 := by
    have seventeen : (H₀ * Polynomial.X ^ 17).coeff 20 = H₀.coeff 3 := Polynomial.coeff_mul_X_pow H₀ 17 3
    have nineteen : (H₀ * Polynomial.X ^ 19).coeff 20 = H₀.coeff 1 := Polynomial.coeff_mul_X_pow H₀ 19 1
    change (H₀ * (1 - ∑ i : Bool, Polynomial.X ^ d i)).coeff 20 = -24
    rw [hSum, mul_sub, mul_one, mul_add, Polynomial.coeff_sub, Polynomial.coeff_add]
    rw [seventeen, nineteen]
    norm_num [H₀, h1053WindowBaseSeries_coeff J hJ 22 hAnn, h₂₀, h₃, h₁]
  have hNonpositive : ¬ (∀ k : Fin (20 + 1), 0 < Q.coeff k) := by
    intro positive
    have hLast := positive ⟨20, by decide⟩
    change 0 < Q.coeff 20 at hLast
    omega
  refine ⟨h1053LateFamilyFromCoordinates J d bas z, ?_, ?_⟩
  · exact h1053LateFamilyFromCoordinates_homogeneous J d bas z
  · have hResult := hFormula z hz 20
    change _ = (if ∀ k : Fin (20 + 1), 0 < Q.coeff k then (Q.coeff 20).toNat else 0) at hResult
    rwa [ite_eq_right hNonpositive] at hResult

#print axioms earlyRelationDegree20

end H1053Consumer
