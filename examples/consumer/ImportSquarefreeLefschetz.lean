module

import PublicationFormalization.H1053.MonomialLefschetzManuscript

open PublicationFormalization.H1053

namespace H1053Consumer

private noncomputable def squarefreeCaps : F06Exponent 5 :=
  Finsupp.onFinset Finset.univ (fun _ => 1) (fun _ _ => Finset.mem_univ _)

/-- In the five-variable squarefree quotient over `ℚ`, multiplying a nonzero
linear form by the cube of the sum of the variables gives a nonzero quartic.
Degrees one and four meet the boundary in Lemma 6.1. -/
theorem squarefreeCubeNonzero (v : f06CapLayer ℚ squarefreeCaps 1) (nonzero : v ≠ 0) :
    (f06CapLefschetzElement ℚ squarefreeCaps).val ^ 3 * v.val ≠ 0 := by
  have window : 4 ≤ f06Weight squarefreeCaps - 1 := by
    simp [f06Weight, squarefreeCaps]
  let shift := f02Shift (f06CapLayer ℚ squarefreeCaps) (f06CapLayer_mul ℚ squarefreeCaps)
    (f06CapLayer_one ℚ squarefreeCaps) (f06CapLefschetzElement ℚ squarefreeCaps) 1 4 (by decide)
  have injective : Function.Injective shift :=
    h1053MonomialLefschetzManuscript (K := ℚ) squarefreeCaps 1 4 (by decide) window
  intro productZero
  have shiftedZero : shift v = 0 := by
    apply Subtype.ext
    simpa [shift] using productZero
  exact nonzero (injective (shiftedZero.trans (map_zero shift).symm))

#print axioms squarefreeCubeNonzero

end H1053Consumer
