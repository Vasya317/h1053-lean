module

import PublicationFormalization.H1053.SmallGeneralFactorsManuscript
import PublicationFormalization.H1053.F06JointRegularLargeDimension

open PublicationFormalization.H1053

namespace H1053Consumer

private def widthFourCaps : List Nat := [3, 3, 3]
private def widthFourOffsets : Fin 2 → Nat := fun i => if i = 0 then 4 else 3

/-- Theorem 6.3 for three quartics with offsets four and three over the rationals. -/
example : F06MixedHilbertSumFormula ℚ widthFourCaps widthFourOffsets ∧
    F06JointRegularHilbertFormula ℚ widthFourCaps widthFourOffsets := by
  have caps : ∀ c ∈ widthFourCaps, 1 ≤ c := by
    intro c hc
    simp [widthFourCaps] at hc
    omega
  have socle : 2 * 4 < widthFourCaps.sum := by decide
  have offsets : ∀ i, widthFourOffsets i ≤ 4 := by decide
  obtain ⟨fixed, p, hp, joint⟩ :=
    h1053SmallGeneralFactors_manuscript (K := ℚ) widthFourCaps caps widthFourOffsets 4
      (by decide) socle offsets
  refine ⟨fixed, p, hp, ?_⟩
  intro coefficients nonzero
  obtain ⟨regular, formula⟩ := joint coefficients nonzero
  exact ⟨regular, fun degree => (formula degree).trans
    (f06Baseline_positiveTruncation_product_eq_sum widthFourCaps widthFourOffsets socle offsets degree).symm⟩

end H1053Consumer
