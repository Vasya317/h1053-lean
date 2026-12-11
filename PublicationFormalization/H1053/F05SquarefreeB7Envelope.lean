module

public import PublicationFormalization.H1053.F05SquarefreePairSpectrum
public import PublicationFormalization.H1053.F03ConormalCount
import Mathlib.Tactic.NormNum

namespace PublicationFormalization.H1053

open scoped BigOperators

/-- Output monomials with an actual disjoint partner in `U` whose
complementary monomial is not forbidden by `W`. -/
@[expose] public def f05SquarefreeBoundaryHit {n : ℕ} (b : ℕ)
    (U W : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (f05SquarefreeLayer n b).filter (fun q =>
    (U.filter (fun p => Disjoint p q ∧ Finset.univ \ (p ∪ q) ∉ W)).Nonempty)

private theorem f05SquarefreeBoundaryCard_pos {n k : ℕ} (hk : k ≤ n) :
    0 < ((f05SquarefreeLayer n k).card : ℝ) := by
  rw [f05SquarefreeLayer, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact Nat.cast_pos.mpr (Nat.choose_pos hk)

/-- The concrete squarefree boundary transport, in either orientation.
Its support estimate refers to actual successful pairs, not to a free
probability variable or to a spectral hypothesis. -/
private theorem f05SquarefreeBoundarySupport_of_moments {n a b : ℕ}
    (hn : a+b ≤ n)
    (hmoments : ∀ V : Finset (Finset (Fin n)), V ⊆ f05SquarefreeLayer n a →
      let ρ := (V.card : ℝ) / (f05SquarefreeLayer n a).card
      let f q := (∑ p ∈ V, if Disjoint p q then (1 : ℝ) else 0) / ((n-b).choose a : ℝ)
      (∑ q ∈ f05SquarefreeLayer n b, (1 / ((f05SquarefreeLayer n b).card : ℝ)) * f q) = ρ ∧
      (∑ q ∈ f05SquarefreeLayer n b, (1 / ((f05SquarefreeLayer n b).card : ℝ)) * (f q-ρ)^2) ≤
        (1/9 : ℝ) * ρ * (1-ρ))
    (U W : Finset (Finset (Fin n))) (hU : U ⊆ f05SquarefreeLayer n a)
    (hne : U.Nonempty) (hW : W ⊆ f05SquarefreeLayer n (n-(a+b))) :
    let ρ := (U.card : ℝ) / (f05SquarefreeLayer n a).card
    let β := (W.card : ℝ) / (n.choose (a+b) : ℝ)
    (max 0 (ρ-β))^2 / (ρ^2 + (1/9 : ℝ) * ρ * (1-ρ)) ≤
      ((f05SquarefreeBoundaryHit b U W).card : ℝ) / (f05SquarefreeLayer n b).card := by
  dsimp only
  let T := f05SquarefreeLayer n b
  let H := f05SquarefreeBoundaryHit b U W
  let D : ℝ := T.card
  let w : ℝ := 1 / D
  let den : ℝ := (n-b).choose a
  let ρ := (U.card : ℝ) / (f05SquarefreeLayer n a).card
  let β := (W.card : ℝ) / (n.choose (a+b) : ℝ)
  let f (q : Finset (Fin n)) := ((U.filter (fun p => Disjoint p q)).card : ℝ) / den
  let G (q : Finset (Fin n)) := U.filter (fun p => Disjoint p q ∧ Finset.univ \ (p ∪ q) ∉ W)
  let g q := ((G q).card : ℝ) / den
  have hd : 0 < D := f05SquarefreeBoundaryCard_pos (by omega)
  have ha : 0 < ((f05SquarefreeLayer n a).card : ℝ) := f05SquarefreeBoundaryCard_pos (by omega)
  have hden : 0 ≤ den := Nat.cast_nonneg _
  have hrho : 0 < ρ := div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hne)) ha
  have hle : ρ ≤ 1 := (div_le_one ha).mpr (Nat.cast_le.mpr (Finset.card_le_card hU))
  have hnrm : (∑ _q ∈ T, w) = 1 := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    change D * (1 / D) = 1
    rw [one_div, mul_inv_cancel₀ hd.ne']
  have hmoment : (∑ q ∈ T, w * f q) = ρ ∧
      (∑ q ∈ T, w * (f q-ρ)^2) ≤ (1/9 : ℝ) * ρ * (1-ρ) := by
    simpa only [Finset.sum_boole] using hmoments U hU
  have hremoved : (∑ q ∈ T, w * (f q-g q)) ≤ β := by
    exact f05SquarefreeRemovedComplementMean hn U W hU hW
  have hgood (q : Finset (Fin n)) (_hq : q ∈ T) : 0 ≤ g q ∧ g q ≤ f q := by
    have hsub : G q ⊆ U.filter (fun p => Disjoint p q) := by
      intro p hp
      have hm := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hm.1, hm.2.1⟩
    exact ⟨div_nonneg (Nat.cast_nonneg _) hden,
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hden⟩
  have hhit : H ⊆ T := Finset.filter_subset _ _
  have hvanish (q : Finset (Fin n)) (hq : q ∈ T) (hhq : q ∉ H) : g q = 0 := by
    have hz : G q = ∅ := Finset.not_nonempty_iff_eq_empty.mp
      (fun hgood => hhq (Finset.mem_filter.mpr ⟨hq, hgood⟩))
    simp only [g, hz, Finset.card_empty, Nat.cast_zero, zero_div]
  have hγ : (1 - (8/9 : ℝ)) = 1/9 := by norm_num
  have he : (∑ q ∈ T, w * f q^2) ≤ ρ^2 + (1/9 : ℝ)*ρ*(1-ρ) := by
    have h := f03SecondMomentBound T (fun _ => w) f ρ (8/9) hnrm hmoment.1
      (by rw [hγ]; exact hmoment.2)
    simpa only [hγ] using h
  have hB : 0 < ρ^2 + (1/9 : ℝ)*ρ*(1-ρ) := add_pos_of_pos_of_nonneg (pow_pos hrho 2)
    (mul_nonneg (mul_nonneg (by norm_num) hrho.le) (sub_nonneg.mpr hle))
  have hp := f03SupportProbability T H (fun _ => w) f g ρ β _ hB hhit
    (fun _ _ => div_nonneg zero_le_one hd.le) hgood hvanish hmoment.1 hremoved he
  simpa only [Finset.sum_const, nsmul_eq_mul, w, mul_one_div] using hp

public theorem f05SquarefreeBoundarySupport {n a b : ℕ}
    (hn : n = 15 ∨ n = 16) (hab : (a = 2 ∧ b = 5) ∨ (a = 5 ∧ b = 2))
    (U W : Finset (Finset (Fin n))) (hU : U ⊆ f05SquarefreeLayer n a)
    (hne : U.Nonempty) (hW : W ⊆ f05SquarefreeLayer n (n-7)) :
    let ρ := (U.card : ℝ) / (f05SquarefreeLayer n a).card
    let β := (W.card : ℝ) / (n.choose 7 : ℝ)
    (max 0 (ρ-β))^2 / (ρ^2 + (1/9 : ℝ) * ρ * (1-ρ)) ≤
      ((f05SquarefreeBoundaryHit b U W).card : ℝ) / (f05SquarefreeLayer n b).card := by
  have hsum : a+b = 7 := by omega
  have hw : W ⊆ f05SquarefreeLayer n (n-(a+b)) := by simpa only [hsum] using hW
  have hm := f05SquarefreeBoundarySupport_of_moments (n := n) (a := a) (b := b)
    (by omega) (by
      rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact f05SquarefreePairCompletionMoments n hn
      · intro V hV
        simpa only [disjoint_comm] using f05SquarefreeFiveCompletionMoments n hn V hV)
    U W hU hne hw
  simpa only [hsum] using hm

/-- Concrete squarefree support in §705, in both orientations. -/
public theorem f05SquarefreeB9BoundarySupport {n a b : ℕ}
    (hn : n = 19 ∨ n = 20) (hab : (a = 2 ∧ b = 7) ∨ (a = 7 ∧ b = 2))
    (U W : Finset (Finset (Fin n))) (hU : U ⊆ f05SquarefreeLayer n a)
    (hne : U.Nonempty) (hW : W ⊆ f05SquarefreeLayer n (n-9)) :
    let ρ := (U.card : ℝ) / (f05SquarefreeLayer n a).card
    let β := (W.card : ℝ) / (n.choose 9 : ℝ)
    (max 0 (ρ-β))^2 / (ρ^2 + (1/9 : ℝ) * ρ * (1-ρ)) ≤
      ((f05SquarefreeBoundaryHit b U W).card : ℝ) / (f05SquarefreeLayer n b).card := by
  have hsum : a+b = 9 := by omega
  have hw : W ⊆ f05SquarefreeLayer n (n-(a+b)) := by simpa only [hsum] using hW
  have hm := f05SquarefreeBoundarySupport_of_moments (n := n) (a := a) (b := b)
    (by omega) (by
      rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (f05SquarefreeSevenCompletionMoments n hn).1
      · intro V hV
        simpa only [disjoint_comm] using (f05SquarefreeSevenCompletionMoments n hn).2 V hV)
    U W hU hne hw
  simpa only [hsum] using hm

/-- The integer envelope follows once the successful monomials are
counted as distinct conormal directions. That geometric premise is explicit. -/
public theorem f05SquarefreeBoundaryIntegerEnvelope {n a b : ℕ}
    (hn : n = 15 ∨ n = 16) (hab : (a = 2 ∧ b = 5) ∨ (a = 5 ∧ b = 2))
    (U W : Finset (Finset (Fin n))) (hU : U ⊆ f05SquarefreeLayer n a)
    (hne : U.Nonempty) (hW : W ⊆ f05SquarefreeLayer n (n-7)) (dimension : ℕ)
    (hcodim : dimension + (f05SquarefreeBoundaryHit b U W).card ≤ (f05SquarefreeLayer n b).card) :
    let ρ := (U.card : ℝ) / (f05SquarefreeLayer n a).card
    let β := (W.card : ℝ) / (n.choose 7 : ℝ)
    dimension ≤ ⌊((f05SquarefreeLayer n b).card : ℝ) *
      (1 - (max 0 (ρ-β))^2 / (ρ^2 + (1/9 : ℝ) * ρ * (1-ρ)))⌋₊ := by
  have hd : 0 < (f05SquarefreeLayer n b).card := Nat.cast_pos.mp
    (f05SquarefreeBoundaryCard_pos (by omega))
  have hγ : 1 - (8/9 : ℝ) = 1/9 := by norm_num
  have h := f03EnvelopeFloor (f05SquarefreeBoundaryHit b U W) (f05SquarefreeLayer n b).card
    dimension hd hcodim ((U.card : ℝ) / (f05SquarefreeLayer n a).card)
    ((W.card : ℝ) / (n.choose 7 : ℝ)) (8/9) (by
      rw [hγ]
      exact f05SquarefreeBoundarySupport hn hab U W hU hne hW)
  simpa only [hγ] using h

/-- When each hit has a leading coordinate in the actual conormal space,
the hit count gives a tangent dimension bound. The distinct-coordinate
condition is supplied by the injective indexing map. -/
public theorem f05SquarefreeBoundaryConormalEnvelope {n a b : ℕ}
    {K E μ : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E] [LinearOrder μ]
    (hn : n = 15 ∨ n = 16) (hab : (a = 2 ∧ b = 5) ∨ (a = 5 ∧ b = 2))
    (U W : Finset (Finset (Fin n))) (hU : U ⊆ f05SquarefreeLayer n a)
    (hne : U.Nonempty) (hW : W ⊆ f05SquarefreeLayer n (n-7))
    (T : Subspace K E) (hD : Module.finrank K E = (f05SquarefreeLayer n b).card)
    (coord : Module.Dual K E →ₗ[K] (μ → K)) (pivot : Finset (Fin n) ↪ μ)
    (hw : ∀ q ∈ f05SquarefreeBoundaryHit b U W, ∃ z : T.dualAnnihilator,
      coord z (pivot q) ≠ 0 ∧ ∀ m, pivot q < m → coord z m = 0) :
    let ρ := (U.card : ℝ) / (f05SquarefreeLayer n a).card
    let β := (W.card : ℝ) / (n.choose 7 : ℝ)
    Module.finrank K T ≤ ⌊((f05SquarefreeLayer n b).card : ℝ) *
      (1 - (max 0 (ρ-β))^2 / (ρ^2 + (1/9 : ℝ) * ρ * (1-ρ)))⌋₊ := by
  have h := f03ConormalCard T coord ((f05SquarefreeBoundaryHit b U W).map pivot) (by
    intro m hm
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hm
    exact hw q hq)
  rw [Finset.card_map, hD] at h
  exact f05SquarefreeBoundaryIntegerEnvelope hn hab U W hU hne hW _ h

/-- The §705 squarefree conormal bound. The bridge from hits to actual
conormal pivots is explicit, as in the earlier layer. -/
public theorem f05SquarefreeB9BoundaryConormalEnvelope {n a b : ℕ}
    {K E μ : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E] [LinearOrder μ]
    (hn : n = 19 ∨ n = 20) (hab : (a = 2 ∧ b = 7) ∨ (a = 7 ∧ b = 2))
    (U W : Finset (Finset (Fin n))) (hU : U ⊆ f05SquarefreeLayer n a)
    (hne : U.Nonempty) (hW : W ⊆ f05SquarefreeLayer n (n-9))
    (T : Subspace K E) (hD : Module.finrank K E = (f05SquarefreeLayer n b).card)
    (coord : Module.Dual K E →ₗ[K] (μ → K)) (pivot : Finset (Fin n) ↪ μ)
    (hw : ∀ q ∈ f05SquarefreeBoundaryHit b U W, ∃ z : T.dualAnnihilator,
      coord z (pivot q) ≠ 0 ∧ ∀ m, pivot q < m → coord z m = 0) :
    let ρ := (U.card : ℝ) / (f05SquarefreeLayer n a).card
    let β := (W.card : ℝ) / (n.choose 9 : ℝ)
    Module.finrank K T ≤ ⌊((f05SquarefreeLayer n b).card : ℝ) *
      (1 - (max 0 (ρ-β))^2 / (ρ^2 + (1/9 : ℝ) * ρ * (1-ρ)))⌋₊ := by
  have h := f03ConormalCard T coord ((f05SquarefreeBoundaryHit b U W).map pivot) (by
    intro m hm
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hm
    exact hw q hq)
  rw [Finset.card_map, hD] at h
  have hd : 0 < (f05SquarefreeLayer n b).card := Nat.cast_pos.mp
    (f05SquarefreeBoundaryCard_pos (by omega))
  have hγ : 1 - (8/9 : ℝ) = 1/9 := by norm_num
  have he := f03EnvelopeFloor (f05SquarefreeBoundaryHit b U W) (f05SquarefreeLayer n b).card
    (Module.finrank K T) hd h ((U.card : ℝ) / (f05SquarefreeLayer n a).card)
    ((W.card : ℝ) / (n.choose 9 : ℝ)) (8/9) (by
      rw [hγ]
      exact f05SquarefreeB9BoundarySupport hn hab U W hU hne hW)
  simpa only [hγ] using he

#print axioms f05SquarefreeBoundarySupport
#print axioms f05SquarefreeB9BoundarySupport
#print axioms f05SquarefreeBoundaryIntegerEnvelope
#print axioms f05SquarefreeBoundaryConormalEnvelope
#print axioms f05SquarefreeB9BoundaryConormalEnvelope

end PublicationFormalization.H1053
