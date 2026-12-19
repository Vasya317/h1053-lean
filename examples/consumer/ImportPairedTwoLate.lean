module

import PublicationFormalization.H1053.ConditionalTwoPairedManuscript

open PublicationFormalization.H1053

namespace H1053Consumer

local notation "R" => MvPolynomial (Fin 21) ℚ
local notation "q(" J "," d ")" => Module.finrank ℚ (F06IdealLayerQuotient J d)

/-- Use Corollary 9.12 over the rationals for four forms of degree 147
and five of degree 148, in degree 150 on two bases of socle degree 156.
The first group rank and full Hilbert agreement are explicit inputs. -/
theorem pairedDegree150 (J J' : Ideal R)
    [FiniteDimensional ℚ (R ⧸ J)] [FiniteDimensional ℚ (R ⧸ J')]
    (first : H1053TwoLateProfile J 156) (second : H1053TwoLateProfile J' 156)
    (hHilbert : ∀ d, q(J,d) = q(J',d))
    (hWidth : h1053LateGroupWidth J 9 6 = 1771)
    (hWidth' : h1053LateGroupWidth J' 9 6 = 1771)
    (hDimension : q(J,6) = 230167)
    (firstRank : H1053HasSecondAdjunctionOpen J 4 147 150 7084)
    (secondRank : H1053HasSecondAdjunctionOpen J' 4 147 150 7084) :
    ∃ r c, H1053HasTwoLateRankCoefficientOpen J 5 4 156 6 r c ∧
      H1053HasTwoLateRankCoefficientOpen J' 5 4 156 6 r c := by
  have hFirst : H1053HasSecondAdjunctionOpen J 4 (156 - 9) (156 - 6)
      (min (4 * h1053LateGroupWidth J 9 6) q(J,6)) := by
    rw [hWidth, hDimension]
    exact firstRank
  have hSecond : H1053HasSecondAdjunctionOpen J' 4 (156 - 9) (156 - 6)
      (min (4 * h1053LateGroupWidth J' 9 6) q(J',6)) := by
    rw [hWidth', ← hHilbert 6, hDimension]
    exact secondRank
  exact h1053TwoLatePairedManuscript J J' first second
    (by decide) (by decide) (by decide) (by decide) hHilbert hFirst hSecond

#print axioms pairedDegree150

end H1053Consumer
