module

import PublicationFormalization.H1053.CoordinateTorsionManuscript

open PublicationFormalization.H1053

namespace H1053Consumer

/-- When the selected coordinate is square-zero, a nonzero degree-one
quotient layer forces nontrivial coordinate torsion in that layer.
This applies Lemma 6.4 at `c = d = 1`, including the top slice of degree zero. -/
theorem squareZeroCoordinateTorsion {n : ℕ} (J : Ideal (MvPolynomial (Fin n) ℚ))
    (baseCap : F06Exponent n) (j : Fin n) (baseZero : baseCap j = 0)
    (containsCap : f06CapIdeal (baseCap + Finsupp.single j 1) ≤ J)
    (layerPositive : 0 < Module.finrank ℚ (h1053IdealGradedLayer J 1)) :
    0 < Module.finrank ℚ (f05IdealCoordinateMul J j 1).ker := by
  have zeroMonomial : 0 ∈ f06Support baseCap 0 := by
    exact (f06MemSupport baseCap 0 0).mpr ⟨zero_le, by simp [f06Weight]⟩
  have topPositive : 0 < Fintype.card (F06LayerIndex baseCap 0) :=
    Fintype.card_pos_iff.mpr ⟨⟨0, zeroMonomial⟩⟩
  have bound : Fintype.card (F06LayerIndex baseCap 0) * Module.finrank ℚ (h1053IdealGradedLayer J 1) ≤
      Fintype.card (F06LayerIndex (baseCap + Finsupp.single j 1) 1) *
        Module.finrank ℚ (f05IdealCoordinateMul J j 1).ker := by
    simpa using f05IdealCoordinateTorsion_manuscript J baseCap j baseZero 1 1 containsCap
  by_contra absent
  have rankZero := Nat.eq_zero_of_not_pos absent
  rw [rankZero, mul_zero] at bound
  exact (not_le_of_gt (Nat.mul_pos topPositive layerPositive)) bound

#print axioms squareZeroCoordinateTorsion

end H1053Consumer
