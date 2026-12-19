module

import PublicationFormalization.H1053.CoordinateTailManuscript

open PublicationFormalization.H1053

namespace H1053Consumer

private abbrev caps : List ℕ := List.replicate 12 1
private noncomputable abbrev cap : F06Exponent caps.length := exponentOfList caps.length caps
private abbrev sourceDegree : Fin 1 → ℕ := fun _ => 1
private abbrev offsets (i : Fin 1) : ℕ := 2+sourceDegree i
private abbrev degrees (i : Fin 1) : ℕ := caps.sum - offsets i

/-- Proposition 6.6 gives rank twelve in degree ten for a form of degree
nine on the twelve-variable squarefree quotient. The source layer is
degree one and the rational ratio is strictly below one. -/
theorem coordinateTailRankTwelve : ∃ coefficients : F06CoefficientIndex cap degrees → ℚ,
    Module.finrank ℚ (f06LayerRelations cap (caps.sum-2)
      (f06FamilyFromCoefficients cap degrees coefficients) degrees) = 12 := by
  have positive : ∀ c ∈ caps, 1 ≤ c := by
    intro c member
    have one : c = 1 := List.eq_of_mem_replicate member
    omega
  have ratio : f05CoordinateRatioValue caps.length 2 1 < 1 := by
    norm_num [f05CoordinateRatioValue]
  obtain ⟨_, ⟨coefficients, valid⟩, formula⟩ := h1053CoordinateTailManuscript (K := ℚ)
    caps 2 1 sourceDegree positive (by decide) (by decide) (by decide) ratio
    (by decide) (fun _ => le_rfl)
  have rankTwelve : min (f06PowerCount caps (caps.sum-2))
      (lateRankLoad Finset.univ (f06PowerCount caps) caps.sum offsets (caps.sum-2)) = 12 := by
    decide
  exact ⟨coefficients, (formula coefficients valid).trans rankTwelve⟩

#print axioms coordinateTailRankTwelve

end H1053Consumer
