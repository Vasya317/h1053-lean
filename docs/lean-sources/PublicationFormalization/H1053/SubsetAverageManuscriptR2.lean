module

public import PublicationFormalization.H1053.QuadBooleanAverage
public import PublicationFormalization.H1053.F06LefschetzRanks
import Lean.Elab.Tactic.Omega

namespace PublicationFormalization.H1053

open QuadBoolean
open scoped BigOperators Matrix

/-- The monomial box defined by the square relations `Xᵢ² = 0`. -/
@[expose] public noncomputable def h1053SquarefreeCapsR2 (n : Nat) : F06Exponent n :=
  Finsupp.onFinset Finset.univ (fun _ => 1) (fun _ _ => Finset.mem_univ _)

/-- Both parts of `lem:subset-average`. Zero-extension represents a
function on the `a`-slice and the dot product with its indicator is the
sum of that function. The multiplication statement is in the actual
retained monomial coordinates of the squarefree quotient. -/
public theorem h1053SubsetAverageAndLefschetzR2 (n : Nat) :
    (∀ a s : Nat, 0 < a → a < s → s ≤ n → s + a ≤ n →
      ∀ f : Cube (Fin n), f ∈ grade a → dot f (layerOne a) = 0 →
        (∀ S : Finset (Fin n), S.card = s → avgIter a (s-a) f S =
          (∑ T ∈ S.powersetCard a, f T) / (s.choose a : ℝ)) ∧
        normalizedSq s (avgIter a (s-a) f) ≤
          (((a : ℝ) / s) * (((n : ℝ) - s) / ((n : ℝ) - a))) * normalizedSq a f) ∧
    (∀ (K : Type*) [Field K] [CharZero K] (u t : Nat), u ≤ t → t ≤ n-u →
      Function.Injective (f06LayerProductMatrix (h1053SquarefreeCapsR2 n) u t
        (f06LefschetzForm (K := K) n ^ (t-u))).mulVec) := by
  constructor
  · intro a s ha has hs _ f hf h0
    have hsum : a + (s-a) = s := Nat.add_sub_of_le has.le
    constructor
    · intro S hS
      simpa only [hS] using (avgIter_apply_layer a (s-a) f S (hS.trans hsum.symm))
    · have hlt : a < Fintype.card (Fin n) := by simpa using has.trans_le hs
      have hle : a + (s-a) ≤ Fintype.card (Fin n) := by simpa only [hsum, Fintype.card_fin] using hs
      simpa only [hsum, Fintype.card_fin] using avgIter_centered_sq_bound ha hlt hle hf h0
  · intro K _ _ u t hut htn
    generalize hd : t - u = d
    have hsum : u + d = t := by omega
    have hcard : f06Weight (h1053SquarefreeCapsR2 n) = n := by
      simp [f06Weight, h1053SquarefreeCapsR2]
    have hbound : 2*u + d ≤ f06Weight (h1053SquarefreeCapsR2 n) := by
      rw [hcard]
      omega
    rw [← hsum]
    exact f06LefschetzMatrix_injective (K := K) (h1053SquarefreeCapsR2 n) u d hbound

#print axioms h1053SubsetAverageAndLefschetzR2

end PublicationFormalization.H1053
