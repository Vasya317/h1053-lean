module

import PublicationFormalization.H1053.FixedCokernelMixedMinimum

open PublicationFormalization.H1053

namespace H1053Consumer

private noncomputable abbrev cap := f05MixedCap 1 2
private noncomputable abbrev multiplicationRank (v : f06CapLayer ℚ cap 1) : ℕ :=
  Module.finrank ℚ (h1053GradedMultiply (f06CapLayer ℚ cap) (f06CapLayer_mul ℚ cap) 1 1 v).range

/-- In the quotient with one cubic and two square generators, Corollary
8.3 gives the minimum rank of multiplication by a nonzero linear form
from degree one to degree two. The minimum is attained and equals two. -/
theorem mixedLinearMinimumRankTwo :
    (∀ v : f06CapLayer ℚ cap 1, v ≠ 0 → 2 ≤ multiplicationRank v) ∧
      ∃ v : f06CapLayer ℚ cap 1, v ≠ 0 ∧ multiplicationRank v = 2 := by
  let X : Polynomial ℤ := Polynomial.X
  let P := (1+X+X^2)^1 * (1+X)^1
  have expanded : P = 1+X+X+X^2+X^2+X^3 := by
    dsimp only [P]
    ring
  have coefficient : P.coeff 1 = 2 := by
    have constant : (1 : Polynomial ℤ).coeff 1 = 0 :=
      Polynomial.coeff_one.trans (ite_eq_right (by decide))
    rw [expanded]
    simp only [Polynomial.coeff_add, constant]
    norm_num [X, Polynomial.coeff_X_pow]
  have minimum := h1053FixedCokernel_mixedMinimum (K := ℚ) 1 2 1 1 (by decide)
  change (∀ v : f06CapLayer ℚ cap 1, v ≠ 0 → P.coeff 1 ≤ (multiplicationRank v : ℤ)) ∧
    ∃ v : f06CapLayer ℚ cap 1, v ≠ 0 ∧ (multiplicationRank v : ℤ) = P.coeff 1 at minimum
  rw [coefficient] at minimum
  constructor
  · intro v nonzero
    exact_mod_cast minimum.1 v nonzero
  · obtain ⟨v, nonzero, rankTwo⟩ := minimum.2
    exact ⟨v, nonzero, by exact_mod_cast rankTwo⟩

#print axioms mixedLinearMinimumRankTwo

end H1053Consumer
