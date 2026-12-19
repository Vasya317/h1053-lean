module

import PublicationFormalization.H1053.ConditionalTwoSharedOpenR5

open PublicationFormalization.H1053

namespace H1053Consumer

local notation "R" => MvPolynomial (Fin 21) ℚ
local notation "q(" J "," d ")" => Module.finrank ℚ (F06IdealLayerQuotient J d)

/-- Apply both archived forms of Theorem 9.11 to the degree-150 witness.
The first-group rank, degree dimensions and profile are explicit inputs. -/
theorem twoLateDegree150 (J : Ideal R) [FiniteDimensional ℚ (R ⧸ J)]
    (profile : H1053TwoLateProfile J 156)
    (firstRank : H1053HasSecondAdjunctionOpen J 4 147 150 7084)
    (h₂ : h1053LateGroupWidth J 8 6 = 231)
    (h₃ : h1053LateGroupWidth J 9 6 = 1771)
    (h₆ : q(J,6) = 230167) :
    H1053HasTwoLateRankCoefficientOpen J 5 4 156 6 8239 221928 ∧
      H1053HasTwoLateSharedOpen J 5 4 156 6 7084 8239 221928 := by
  have first : H1053HasSecondAdjunctionOpen J 4 (156 - 9) (156 - 6)
      (min (4 * h1053LateGroupWidth J 9 6) q(J,6)) := by
    rw [h₃, h₆]
    exact firstRank
  have mixed := h1053TwoLateManuscript_rank_coefficient_open
    (a := 5) J profile (by decide) (by decide) (by decide) first
  have shared := h1053TwoLateManuscript_both_ranks_coefficient_open
    (a := 5) J profile (by decide) (by decide) (by decide) first
  rw [h₂, h₃, h₆] at mixed shared
  exact ⟨mixed, shared⟩

#print axioms twoLateDegree150

end H1053Consumer
