module

import PublicationFormalization.H1053.HybridCappedManuscript

open PublicationFormalization.H1053

namespace H1053Consumer

/-- Under the full-fiber hypotheses, no normalized chart of the capped
hybrid pencil has exact rank zero. This uses the dimension loss of one
in Proposition 7.2. -/
theorem cappedHybridRankZeroEmpty {n a b d : ℕ} (cap : F06Exponent n)
    (order : MonomialOrder (Fin n)) (law : H1053HybridLaw cap a b d)
    (j : F06LayerIndex cap b) :
    IsEmpty (h1053ExactRankPrimeLocus (h1053HybridPencil ℚ cap a b) j 0) := by
  rcases h1053CappedHybrid_chart_dimension (K := ℚ) cap order law j 0 with empty | ⟨dimension, _, bound⟩
  · exact empty
  · have impossible : (dimension : ℝ) ≤ -1 := by
      simpa using bound
    have nonnegative : (0 : ℝ) ≤ dimension := by positivity
    linarith

#print axioms cappedHybridRankZeroEmpty

end H1053Consumer
