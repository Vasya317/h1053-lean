module

import PublicationFormalization.H1053.LowProductsManuscriptScopeR2

open PublicationFormalization.H1053
open scoped BigOperators

namespace H1053Consumer

local notation "R" => MvPolynomial (Fin 3) ℚ
local notation "H" => MvPolynomial.homogeneousSubmodule (Fin 3) ℚ
local notation "A(" J ")" => h1053ImageLayer (Ideal.Quotient.mkₐ ℚ J)
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The finite-list part of Lemma 9.1 gives a cubic that kills degree four
on a base with socle degree five when low products survive through degree
two and the first and fourth base dimensions are both three. -/
theorem lowProductsFourthLayer (J : Ideal R) [FiniteDimensional ℚ (R ⧸ J)]
    (homogeneous : J.IsHomogeneous H) (trace : (R ⧸ J) →ₗ[ℚ] ℚ)
    (disjoint : ∀ t < 5, Disjoint (A(J) t) (A(J) 5))
    (socle : ∀ x : R ⧸ J, (∀ j, x * Ideal.Quotient.mk J (MvPolynomial.X j) = 0) → x ∈ A(J) 5)
    (top : Module.finrank ℚ (A(J) 5) = 1) (traceNonzero : ∃ x ∈ A(J) 5, trace x ≠ 0)
    (survives : h1053LowProductsSurvive J 2)
    (base : Polynomial ℤ) (coefficients : ∀ t, base.coeff t = Module.finrank ℚ (F06IdealLayerQuotient J t))
    (first : Module.finrank ℚ (F06IdealLayerQuotient J 1) = 3)
    (fourth : Module.finrank ℚ (F06IdealLayerQuotient J 4) = 3) :
    ∃ cubic : R, cubic.IsHomogeneous 3 ∧
      Module.finrank ℚ (F06IdealLayerQuotient (J ⊔ Ideal.span {cubic}) 4) = 0 := by
  let basis := fun _ : Fin 1 => Module.finBasis ℚ (A(J) 3)
  let Q := base * (1-Polynomial.X^3)
  obtain ⟨_, _, ⟨z, valid⟩, formula⟩ := h1053LowProductsFullFiniteListR2 J homogeneous 5 2 (by decide)
    (fun _ : Fin 1 => 2) (fun _ => le_rfl) trace disjoint socle top traceNonzero survives basis base coefficients
  let forms := h1053LateFamilyFromCoordinates J (fun _ : Fin 1 => 3) basis z
  have coefficient : Q.coeff 4 = 0 := by
    dsimp only [Q]
    rw [mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow]
    rw [coefficients 4, coefficients 1, fourth, first]
    norm_num
  have stop : ¬ ∀ k : Fin 5, 0 < Q.coeff k := by
    intro positive
    have last := positive ⟨4, by decide⟩
    change 0 < Q.coeff 4 at last
    omega
  refine ⟨forms 0, h1053LateFamilyFromCoordinates_homogeneous J (fun _ : Fin 1 => 3) basis z 0, ?_⟩
  have rangeOne : Set.range forms = {forms 0} := by
    ext f
    constructor
    · rintro ⟨i, rfl⟩
      have indexZero : i = 0 := Subsingleton.elim _ _
      subst i
      exact Set.mem_singleton _
    · intro same
      exact ⟨0, (Set.mem_singleton_iff.mp same).symm⟩
  have evaluated := formula z valid 4
  simp only [Fin.prod_univ_one] at evaluated
  change Module.finrank ℚ (F06IdealLayerQuotient (J ⊔ Ideal.span (Set.range forms)) 4) =
    (if ∀ k : Fin 5, 0 < Q.coeff k then (Q.coeff 4).toNat else 0) at evaluated
  rw [rangeOne] at evaluated
  simpa [stop] using evaluated

#print axioms lowProductsFourthLayer

end H1053Consumer
