module

import PublicationFormalization.H1053.QuadLinearHilbertSeries
import PublicationFormalization.H1053.GradedRankToHilbert
import PublicationFormalization.H1053.MonomialPerfectPairingManuscript

open PublicationFormalization.H1053

namespace H1053Consumer

/-- Two late forms, with offsets 1 and 2, on a five-variable quadratic base. -/
def lateOffsets : Fin 2 → Nat := fun i => i.val + 1

private theorem lateOffsets_le : ∀ i, lateOffsets i ≤ 2 := by decide

-- Fixed coordinate squares: `List.replicate 5 1` is the exponent-minus-one list.
example : F06MixedHilbertSumFormula ℚ (List.replicate 5 1) lateOffsets :=
  (h1053QuadraticFull (K := ℚ) 5 2 (by decide) lateOffsets lateOffsets_le).1

-- Jointly general regular quadrics: use the other conclusion of the same theorem.
example : F06JointRegularHilbertFormula ℚ (List.replicate 5 1) lateOffsets :=
  (h1053QuadraticFull (K := ℚ) 5 2 (by decide) lateOffsets lateOffsets_le).2

#check PublicationFormalization.H1053.h1053QuadraticFull
#check PublicationFormalization.H1053.h1053HilbertSeries_from_gradedRanks
#check PublicationFormalization.H1053.h1053MonomialPerfectPairing

end H1053Consumer
