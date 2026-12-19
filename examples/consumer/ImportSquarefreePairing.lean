module

import PublicationFormalization.H1053.MonomialPerfectPairingManuscript

open PublicationFormalization.H1053

namespace H1053Consumer

private noncomputable def squarefreeCaps : F06Exponent 3 :=
  Finsupp.onFinset Finset.univ (fun _ => 1) (fun _ _ => Finset.mem_univ _)

/-- In the three-variable squarefree quotient over `ℚ`, a linear form whose
products with all quadratics have zero socle coefficient is zero. This applies
the perfect pairing shared by Example 1.3 and Lemma 3.2. -/
theorem squarefreeLinearRadicalZero
    (v : F06LayerIndex squarefreeCaps 1 → ℚ)
    (vanishes : ∀ w : F06LayerIndex squarefreeCaps 2 → ℚ,
      (f06LayerRepresentative squarefreeCaps 1 v *
        f06LayerRepresentative squarefreeCaps 2 w).coeff squarefreeCaps = 0) :
    v = 0 := by
  have complementary : 1 + 2 = f06Weight squarefreeCaps := by
    simp [f06Weight, squarefreeCaps]
  obtain ⟨pairing, coefficient⟩ :=
    h1053MonomialPerfectPairing (K := ℚ) squarefreeCaps 1 2 complementary
  apply pairing.injective
  rw [map_zero]
  apply LinearMap.ext
  intro w
  simp only [coefficient, vanishes, LinearMap.zero_apply]

#print axioms squarefreeLinearRadicalZero

end H1053Consumer
