module

import PublicationFormalization.H1053.GradedRankOpen

open PublicationFormalization.H1053
open scoped BigOperators Pointwise

namespace H1053Consumer

variable {R I : Type*} [CommRing R] [Algebra ℚ R] [Fintype I] [FiniteDimensional ℚ R]

private noncomputable abbrev quotientDimension (A : ℕ → Submodule ℚ R) (e : I → ℕ)
    (g : ∀ i, A (e i)) (t : ℕ) : ℕ :=
  Module.finrank ℚ (A t ⧸ h1053HomogeneousIdealPart A (Ideal.span (Set.range fun i => (g i).val)) t)

private noncomputable abbrev rankBound (A : ℕ → Submodule ℚ R) (e : I → ℕ) (s : ℕ) : ℕ :=
  min (Module.finrank ℚ (A s)) (∑ i : {i // e i ≤ s}, Module.finrank ℚ (A (s-e i.val)))

/-- Separate degree witnesses give a single family whose ideal fills the
degree-`s` component when the active source dimension is large enough. -/
theorem commonRankWitnessFillsLayer (A : ℕ → Submodule ℚ R) [GradedRing A]
    (multiplication : F02GradedMultiplication A) (N : ℕ) (e : I → ℕ)
    (witnesses : ∀ t ≤ N, ∃ g : ∀ i, A (e i),
      Module.finrank ℚ (h1053LateGradedLayerMap A multiplication e g t).range = rankBound A e t)
    (s : ℕ) (inside : s ≤ N)
    (sourceEnough : Module.finrank ℚ (A s) ≤ ∑ i : {i // e i ≤ s}, Module.finrank ℚ (A (s-e i.val))) :
    ∃ g : ∀ i, A (e i), h1053HomogeneousIdealPart A (Ideal.span (Set.range fun i => (g i).val)) s = ⊤ := by
  obtain ⟨_, _, ⟨z, valid⟩, ranks⟩ := h1053LateGraded_commonOpen A multiplication N e witnesses
  let g : ∀ i, A (e i) := (Module.finBasis ℚ (∀ i, A (e i))).equivFun.symm z
  refine ⟨g, ?_⟩
  rw [← h1053LateGradedLayerMap_range A multiplication e g s]
  apply Submodule.eq_top_of_finrank_eq
  exact (ranks z valid s inside).trans (min_eq_left sourceEnough)

/-- For a fixed maximal-rank family, a nonpositive predicted coefficient
makes every quotient layer at or above that degree vanish. -/
theorem maximalRanksGiveVanishingTail (A : ℕ → Submodule ℚ R) [GradedRing A]
    (multiplication : F02GradedMultiplication A) (generated : ∀ s, A (s+1) ≤ A 1 * A s)
    (N : ℕ) (above : ∀ s, N < s → A s = ⊥) (e : I → ℕ) (g : ∀ i, A (e i))
    (H : Polynomial ℤ) (baseCoefficients : ∀ s, H.coeff s = Module.finrank ℚ (A s))
    (ranks : ∀ s ≤ N, Module.finrank ℚ (h1053LateGradedLayerMap A multiplication e g s).range = rankBound A e s)
    (cutoff : ℕ) (nonpositive : (H * (1-∑ i, Polynomial.X^(e i))).coeff cutoff ≤ 0) :
    ∀ t ≥ cutoff, quotientDimension A e g t = 0 := by
  intro t past
  let P := H * (1-∑ i, Polynomial.X^(e i))
  have stop : ¬ ∀ s : Fin (t+1), 0 < P.coeff s := by
    intro positive
    exact (not_lt_of_ge nonpositive) (positive ⟨cutoff, Nat.lt_succ_of_le past⟩)
  have formula := h1053HilbertSeries_from_gradedRanks A multiplication generated N above e g H baseCoefficients ranks t
  change quotientDimension A e g t = (if ∀ s : Fin (t+1), 0 < P.coeff s then (P.coeff t).toNat else 0) at formula
  simpa [stop] using formula

/-- The common Hilbert-series open gives one family whose quotient layers
all vanish beyond the first supplied nonpositive coefficient. -/
theorem commonHilbertOpenGivesVanishingTail (A : ℕ → Submodule ℚ R) [GradedRing A]
    (multiplication : F02GradedMultiplication A) (generated : ∀ s, A (s+1) ≤ A 1 * A s)
    (N : ℕ) (above : ∀ s, N < s → A s = ⊥) (e : I → ℕ)
    (H : Polynomial ℤ) (baseCoefficients : ∀ s, H.coeff s = Module.finrank ℚ (A s))
    (witnesses : ∀ s ≤ N, ∃ g : ∀ i, A (e i),
      Module.finrank ℚ (h1053LateGradedLayerMap A multiplication e g s).range = rankBound A e s)
    (cutoff : ℕ) (nonpositive : (H * (1-∑ i, Polynomial.X^(e i))).coeff cutoff ≤ 0) :
    ∃ g : ∀ i, A (e i), ∀ t ≥ cutoff, quotientDimension A e g t = 0 := by
  obtain ⟨_, _, ⟨z, valid⟩, formula⟩ :=
    h1053HilbertSeries_on_commonRankOpen A multiplication generated N above e H baseCoefficients witnesses
  let g : ∀ i, A (e i) := (Module.finBasis ℚ (∀ i, A (e i))).equivFun.symm z
  refine ⟨g, ?_⟩
  intro t past
  let P := H * (1-∑ i, Polynomial.X^(e i))
  have stop : ¬ ∀ s : Fin (t+1), 0 < P.coeff s := by
    intro positive
    exact (not_lt_of_ge nonpositive) (positive ⟨cutoff, Nat.lt_succ_of_le past⟩)
  have evaluated := formula z valid t
  change quotientDimension A e g t = (if ∀ s : Fin (t+1), 0 < P.coeff s then (P.coeff t).toNat else 0) at evaluated
  simpa [stop] using evaluated

#print axioms commonRankWitnessFillsLayer
#print axioms maximalRanksGiveVanishingTail
#print axioms commonHilbertOpenGivesVanishingTail

end H1053Consumer
