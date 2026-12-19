module

import PublicationFormalization.H1053.SubsetAverageManuscriptR2

open PublicationFormalization.H1053
open PublicationFormalization.H1053.QuadBoolean
open scoped BigOperators Matrix

namespace H1053Consumer

/-- On six coordinates, a centered function supported on singletons is
averaged over the three singletons of a triple. Lemma 5.1 bounds the
normalized squared norm of this average by one fifth of the original. -/
theorem centeredSingletonAverage (f : Cube (Fin 6))
    (supported : f ∈ grade 1) (centered : dot f (layerOne 1) = 0) :
    (∀ S : Finset (Fin 6), S.card = 3 →
      avgIter 1 2 f S = (∑ T ∈ S.powersetCard 1, f T) / 3) ∧
    normalizedSq 3 (avgIter 1 2 f) ≤ (1/5 : ℝ) * normalizedSq 1 f := by
  obtain ⟨average, contraction⟩ := (h1053SubsetAverageAndLefschetzR2.{0} 6).1
    1 3 (by decide) (by decide) (by decide) (by decide) f supported centered
  constructor
  · intro S size
    have value := average S size
    norm_num at value ⊢
    exact value
  · norm_num at contraction
    exact contraction

#print axioms centeredSingletonAverage

end H1053Consumer
