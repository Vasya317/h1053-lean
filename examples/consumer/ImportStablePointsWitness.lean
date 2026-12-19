module

import PublicationFormalization.H1053.StablePointsManuscriptScopeR2
import Mathlib.Tactic.NormNum

open PublicationFormalization.H1053
open scoped BigOperators

namespace H1053Consumer

private def stableOffset : Bool → ℕ
  | false => 7
  | true => 6

private theorem stableOffset_le (j : Bool) : stableOffset j ≤ 7 := by
  cases j <;> decide

/-- Apply Theorem 9.10 at socle degree 88 with forms of degrees 81 and 82.
The interpolation and low Hilbert profile are supplied by the grid construction.
The conclusion gives the degree-82 dimension after adjoining the two forms. -/
theorem stablePointsDegree82 {ι : Type*} [Fintype ι]
    (P : ι → Fin 16 → ℚ) (hP : ∀ i, P i ≠ 0)
    (α : ι → ℚ) (hα : ∀ i, α i ≠ 0)
    (hs : Function.Surjective (stablePointsDegreeEvaluation P 81))
    (hprof : ∀ d, 1 ≤ d → d ≤ 6 →
      Module.finrank ℚ (F06IdealLayerQuotient (stablePointsApolarIdeal P α 88) d) =
        stablePointsProfile d) :
    let J := stablePointsApolarIdeal P α 88
    ∃ F : ∀ j : Bool, MvPolynomial.homogeneousSubmodule (Fin 16) ℚ (88 - stableOffset j),
      Module.finrank ℚ (F06IdealLayerQuotient
        (J ⊔ Ideal.span (Set.range (fun j => (F j : MvPolynomial (Fin 16) ℚ)))) 82) = 53839 := by
  classical
  let J := stablePointsApolarIdeal P α 88
  let h (d : ℕ) := Module.finrank ℚ (F06IdealLayerQuotient J d)
  let Q := stablePointsBaseHilbert P α 88 * ∏ j : Bool, (1 - Polynomial.X ^ (88 - stableOffset j))
  have hEval (d : ℕ) (hd : d ≤ 7) : h d = stablePointsRank P d :=
    stablePointsQuotientLayerRank_low P hP α hα (by decide) hd hs
  have h₁ : h 1 = 16 := hprof 1 (by decide) (by decide)
  have h₆ : h 6 = 53856 := hprof 6 (by decide) (by decide)
  have h₀ : h 0 = 1 := by
    rw [hEval 0 (by decide)]
    exact stablePointsRankZero_of_positive P (d := 1) (by
      rw [← hEval 1 (by decide), h₁]
      decide)
  have h₈₂ : h 82 = 53856 :=
    (stablePointsQuotientLayerRank_symmetric P α 88 82 6 (by decide)).trans h₆
  have h₈₁ : 53856 ≤ h 81 := by
    change 53856 ≤ Module.finrank ℚ (F06IdealLayerQuotient J 81)
    rw [stablePointsQuotientLayerRank_symmetric P α 88 81 7 (by decide)]
    change 53856 ≤ h 7
    rw [← h₆, hEval 6 (by decide), hEval 7 (by decide)]
    exact stablePointsRank_mono_degree P hP (by decide)
  have hBase (d : ℕ) (hd : d ≤ 82) : 0 < h d := by
    by_contra! hzero
    have hdz : h d = 0 := Nat.eq_zero_of_le_zero hzero
    have ht : h 82 = 0 := f06PolynomialQuotientZeroAbove J hd hdz
    omega
  have hCoeff (d : ℕ) (hd : d ≤ 88) :
      Q.coeff d = (h d : ℤ) - (if 81 ≤ d then (h (d - 81) : ℤ) else 0) -
        (if 82 ≤ d then (h (d - 82) : ℤ) else 0) := by
    change (stablePointsBaseHilbert P α 88 *
      ∏ j : Bool, (1 - Polynomial.X ^ (88 - stableOffset j))).coeff d = _
    have hBool : (Finset.univ : Finset Bool) = {false, true} := by
      ext j
      cases j <;> simp
    rw [lateProductCoefficient Finset.univ stableOffset _ (B := 7) (by decide)
      (fun j _ => stableOffset_le j) hd, hBool]
    simp only [Finset.sum_insert (by decide : false ∉ ({true} : Finset Bool)),
      Finset.sum_singleton, stableOffset, show (88 : ℕ) - 7 = 81 by decide,
      show (88 : ℕ) - 6 = 82 by decide, stablePointsBaseHilbert_coeff]
    change (h d : ℤ) - ((if 81 ≤ d then (h (d - 81) : ℤ) else 0) +
      (if 82 ≤ d then (h (d - 82) : ℤ) else 0)) = _
    omega
  have hPositive (k : Fin (82 + 1)) : 0 < Q.coeff k := by
    have hk : k.val ≤ 82 := Nat.le_of_lt_succ k.isLt
    rw [hCoeff k.val (by omega)]
    by_cases hlt : k.val < 81
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_zero, sub_zero]
      exact_mod_cast hBase k.val hk
    · have hcases : k.val = 81 ∨ k.val = 82 := by omega
      rcases hcases with h81 | h82
      · rw [h81]
        norm_num [h₀]
        omega
      · rw [h82]
        norm_num [h₀, h₁, h₈₂]
  obtain ⟨L, A, _, ⟨z, hz⟩, hFormula⟩ := h1053StablePointsManuscriptR2 P hP α hα
    (N := 88) (by decide) stableOffset stableOffset_le hs hprof
  refine ⟨fun j => ∑ s, z ⟨j, s⟩ • L j s, ?_⟩
  have hd := hFormula z hz 82
  change _ = (if ∀ k : Fin (82 + 1), 0 < Q.coeff k then (Q.coeff 82).toNat else 0) at hd
  rw [ite_eq_left hPositive, hCoeff 82 (by decide)] at hd
  norm_num [h₀, h₁, h₈₂] at hd
  exact hd

#print axioms stablePointsDegree82

end H1053Consumer
