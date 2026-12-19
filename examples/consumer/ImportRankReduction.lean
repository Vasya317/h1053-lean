module

import PublicationFormalization.H1053.RankReductionManuscript

open PublicationFormalization.H1053

namespace H1053Consumer

private abbrev caps : List ℕ := List.replicate 5 1
private noncomputable abbrev cap : F06Exponent caps.length := exponentOfList caps.length caps
private abbrev offsets : Fin 1 → ℕ := fun _ => 1
private abbrev degrees (i : Fin 1) : ℕ := caps.sum - offsets i

/-- Proposition 4.1 turns the exact-rank chart bound over the algebraic
closure into rank one over `ℚ` in degree four for a single quartic on the
five-variable squarefree quotient. The geometric premise is explicit. -/
theorem rankReductionSingleQuartic
    (geometry : ∀ (i : {i // 1 ≤ offsets i}) j (r : ℕ),
      let a := offsets i.val - 1
      let Z := h1053ExactRankPrimeLocus (h1053RankReduction_matrix (AlgebraicClosure ℚ) cap 1 a) j r
      Nonempty Z → ∃ d : ℕ, Order.krullDim Z ≤ (d : WithBot ℕ∞) ∧
        Fintype.card (F06LayerIndex cap a) * (d+1) ≤ Fintype.card (F06LayerIndex cap 1) * r) :
    ∃ coefficients : F06CoefficientIndex cap degrees → ℚ,
      Module.finrank ℚ (f06LayerRelations cap (caps.sum-1)
        (f06FamilyFromCoefficients cap degrees coefficients) degrees) = 1 := by
  obtain ⟨_, ⟨coefficients, valid⟩, formula⟩ := h1053RankReduction_manuscript
    caps 1 offsets (by decide) (fun _ => show 1 ≤ 5 from by decide) geometry
  have rankOne : min (f06PowerCount caps 1)
      (lateRankLoad Finset.univ (f06PowerCount caps) caps.sum offsets (caps.sum-1)) = 1 := by
    decide
  exact ⟨coefficients, (formula coefficients valid).trans rankOne⟩

#print axioms rankReductionSingleQuartic

end H1053Consumer
