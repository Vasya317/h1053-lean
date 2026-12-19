module

import PublicationFormalization.H1053.AllCubicShadowManuscript

open PublicationFormalization.H1053

namespace H1053Consumer

private noncomputable abbrev cap := h1053AllCubicCap 6

/-- In the six-variable all-cubic quotient, Proposition 7.1 turns a shadow
fraction of three fifths into a bound of three sevenths for the fraction
of degree-two source vectors. The closure under degree-seven monomial
multipliers is an explicit premise. -/
theorem allCubicShadowFraction (order : MonomialOrder (Fin 6))
    (U : Submodule ℚ (F06LayerIndex cap 2 → ℚ))
    (S : Submodule ℚ (F06LayerIndex cap 9 → ℚ))
    (closed : ∀ (v : F06LayerIndex cap 2 → ℚ), v ∈ U → ∀ q : F06LayerIndex cap 7,
      (fun t => (f06LayerRepresentative cap 2 v * MvPolynomial.monomial q.val 1).coeff t.val) ∈ S)
    (shadow : (Module.finrank ℚ S : ℝ) / (Fintype.card (F06LayerIndex cap 3) : ℝ) = 3/5) :
    (Module.finrank ℚ U : ℝ) / (Fintype.card (F06LayerIndex cap 2) : ℝ) ≤ 3/7 := by
  have proper : (Module.finrank ℚ S : ℝ) / (Fintype.card (F06LayerIndex cap 3) : ℝ) < 1 := by
    rw [shadow]
    norm_num
  have bound := (h1053AllCubicShadow_manuscript (B := 5) (u := 3) (a := 2)
    (by decide) (by decide) (by decide) order U S closed proper).1
  rw [shadow] at bound
  norm_num at bound ⊢
  exact bound

#print axioms allCubicShadowFraction

end H1053Consumer
