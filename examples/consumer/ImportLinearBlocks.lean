module

import PublicationFormalization.H1053.LinearBlocksManuscript

open PublicationFormalization.H1053

namespace H1053Consumer

private abbrev caps : List ℕ := List.replicate 3 2 ++ List.replicate 1 1
private noncomputable abbrev cap : F06Exponent caps.length := exponentOfList caps.length caps
private abbrev offsets : Fin 1 ⊕ Fin 1 → ℕ := Sum.elim (fun _ => 2+1) (fun _ => 2)
private abbrev degrees (i : Fin 1 ⊕ Fin 1) : ℕ := caps.sum - offsets i

/-- With three cubics and one square, Proposition 6.2 gives a pair of forms
of degrees four and five whose multiplication relations have rank five in
degree five. The socle bound is attained at `2 * 2 + 3 = 7`. -/
theorem linearBlocksRankFive : ∃ coefficients : F06CoefficientIndex cap degrees → ℚ,
    Module.finrank ℚ (f06LayerRelations cap (caps.sum-2)
      (f06FamilyFromCoefficients cap degrees coefficients) degrees) = 5 := by
  obtain ⟨_, ⟨coefficients, valid⟩, formula⟩ :=
    h1053LinearBlocksManuscript (K := ℚ) 1 3 2 1 1 (by decide) (by decide)
  have exactRank : min (1 * caps.length + 1) (f06PowerCount caps 2) = 5 := by decide
  exact ⟨coefficients, (formula coefficients valid).trans exactRank⟩

#print axioms linearBlocksRankFive

end H1053Consumer
