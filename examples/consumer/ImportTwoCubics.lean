module

import PublicationFormalization.H1053.SmallMixedExampleManuscriptR3

open PublicationFormalization.H1053

namespace H1053Consumer

/-- Obtain a pair of cubic coefficient tuples over the rationals with
the degree-three and degree-four dimensions from Example 1.3. -/
example :
    let cs : List Nat := [1, 1, 2]
    let cap := exponentOfList cs.length cs
    let degree (_ : Fin 2) := 3
    ∃ coefficients : F06CoefficientIndex cap degree → ℚ,
      (Module.finrank ℚ (MvPolynomial.homogeneousSubmodule (Fin cs.length) ℚ 3 ⧸
        f06IdealDegreeRelations cap 3 (f06FamilyFromCoefficients cap degree coefficients)) = 1) ∧
      (Module.finrank ℚ (MvPolynomial.homogeneousSubmodule (Fin cs.length) ℚ 4 ⧸
        f06IdealDegreeRelations cap 4 (f06FamilyFromCoefficients cap degree coefficients)) = 0) := by
  obtain ⟨_, Q, ⟨coefficients, hcoefficients⟩, hquotient⟩ :=
    h1053SmallMixedExampleR3 (K := ℚ)
  refine ⟨coefficients, ?_, ?_⟩
  · simpa [h1053SmallExpectedHilbertR3] using hquotient coefficients hcoefficients 3
  · simpa [h1053SmallExpectedHilbertR3] using hquotient coefficients hcoefficients 4

end H1053Consumer
