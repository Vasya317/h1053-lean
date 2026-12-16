module

import PublicationFormalization.H1053.MonomialVariableB

open PublicationFormalization.H1053

namespace H1053Consumer

private def quarticCaps : List Nat := List.replicate 20 3
private def quarticOffsets : Fin 2 → Nat := fun i => if i = 0 then 5 else 4

/-- Corollary 6.7 for twenty quartics and offsets 5 and 4 over the rationals. -/
example : F06MixedHilbertSumFormula ℚ quarticCaps quarticOffsets ∧
    F06JointRegularHilbertFormula ℚ quarticCaps quarticOffsets := by
  have caps : ∀ c ∈ quarticCaps, 1 ≤ c := by
    intro c hc
    simp [quarticCaps] at hc
    omega
  exact h1053MonomialVariableB_T1 quarticCaps quarticOffsets 5
    caps (by decide) (by decide) (by decide)

-- Nineteen quartics do not satisfy the strict numerical hypothesis.
example : ¬ (5 ^ 2 + 3 * 5 < 2 * (List.replicate 19 3).length + 1) := by decide

end H1053Consumer
