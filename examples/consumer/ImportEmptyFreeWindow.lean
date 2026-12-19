module

import PublicationFormalization.H1053.FreeWindowManuscriptScopeR3

open PublicationFormalization.H1053

namespace H1053Consumer

private abbrev caps : List ℕ := [1, 1, 1]
private abbrev offsets : Fin 0 → ℕ := Fin.elim0
private abbrev degrees := f06JointDegrees caps offsets
private noncomputable abbrev box := f06WideCap caps.length (caps.sum+1)

/-- The empty extra list in Corollary 9.3 gives a generic base of three
quadrics with a one-dimensional cubic layer and a zero quartic layer. -/
theorem emptyFreeWindowTopAndAbove : ∃ coefficients : F06CoefficientIndex box degrees → ℚ,
    let J := Ideal.span (Set.range (f06FamilyFromCoefficients box degrees coefficients))
    Module.finrank ℚ (F06IdealLayerQuotient J 3) = 1 ∧
    Module.finrank ℚ (F06IdealLayerQuotient J 4) = 0 := by
  have capsPositive : ∀ c ∈ caps, 1 ≤ c := by
    intro c member
    simp [caps] at member
    omega
  have joint := h1053JointFreeWindowManuscriptR3 (K := ℚ) caps (by decide) capsPositive
    offsets 1 capsPositive (fun i => Fin.elim0 i)
  obtain ⟨_, ⟨coefficients, valid⟩, formula⟩ := joint
  let base := f06BaselinePolynomial caps
  have positive : ∀ k : Fin 4, 0 < base.coeff k := by
    intro k
    have count : 0 < f06PowerCount caps k := f06BaselineCount_positive caps k (Nat.le_of_lt_succ k.isLt)
    change 0 < (f06BaselinePolynomial caps).coeff k
    rw [f06BaselinePolynomial_coeff]
    exact_mod_cast count
  have top : base.coeff 3 = 1 := by
    change (f06BaselinePolynomial caps).coeff caps.sum = 1
    rw [f06BaselinePolynomial_coeff, f06BaselineCount_socle]
    rfl
  have above : base.coeff 4 = 0 := by
    change (f06BaselinePolynomial caps).coeff 4 = 0
    rw [f06BaselinePolynomial_coeff, f06BaselineCount_zero_above caps 4 (by decide)]
    rfl
  refine ⟨coefficients, ?_, ?_⟩
  · have dimension := formula coefficients valid 3
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at dimension
    change Module.finrank ℚ (F06IdealLayerQuotient
      (Ideal.span (Set.range (f06FamilyFromCoefficients box degrees coefficients))) 3) =
      (if ∀ k : Fin 4, 0 < base.coeff k then (base.coeff 3).toNat else 0) at dimension
    simpa [positive, top] using dimension
  · have dimension := formula coefficients valid 4
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at dimension
    change Module.finrank ℚ (F06IdealLayerQuotient
      (Ideal.span (Set.range (f06FamilyFromCoefficients box degrees coefficients))) 4) =
      (if ∀ k : Fin 5, 0 < base.coeff k then (base.coeff 4).toNat else 0) at dimension
    simpa [above] using dimension

#print axioms emptyFreeWindowTopAndAbove

end H1053Consumer
