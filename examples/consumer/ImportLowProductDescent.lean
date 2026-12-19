module

import PublicationFormalization.H1053.LowProductsScalarDescentR3
import all PublicationFormalization.H1053.FreeWindowCommon

open PublicationFormalization.H1053

namespace H1053Consumer

attribute [local instance] MvPolynomial.gradedAlgebra

/-- When the products of low-degree classes survive after scalar extension,
the descent part of Lemma 9.1 gives nonzero products of pairs of nonzero
linear classes over the rationals. -/
theorem rationalLinearProductsSurvive {n : ℕ} {E : Type*} [Field E] [Algebra ℚ E]
    (J : Ideal (MvPolynomial (Fin n) ℚ))
    (homogeneous : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) ℚ))
    (extension : h1053LowProductsSurvive (J.map (MvPolynomial.map (algebraMap ℚ E))) 2)
    (x y : MvPolynomial (Fin n) ℚ ⧸ J)
    (xLinear : x ∈ h1053ImageLayer (Ideal.Quotient.mkₐ ℚ J) 1)
    (yLinear : y ∈ h1053ImageLayer (Ideal.Quotient.mkₐ ℚ J) 1)
    (xNonzero : x ≠ 0) (yNonzero : y ≠ 0) : x*y ≠ 0 := by
  have ground := h1053LowProductsSurvive_descendsR3 J homogeneous 2 extension
  exact ground 1 1 (by decide) x y xLinear yLinear xNonzero yNonzero

#print axioms rationalLinearProductsSurvive

end H1053Consumer
