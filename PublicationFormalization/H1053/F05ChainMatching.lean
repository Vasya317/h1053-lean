module

public import PublicationFormalization.H1053.F05LayerLogConcavity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace PublicationFormalization.H1053

private def f05Prefix (f : ℕ → ℚ) (r : ℕ) := ∑ i ∈ Finset.range r, f i

private theorem f05Prefix_mono {f : ℕ → ℚ} (hf : ∀ i, 0 ≤ f i)
    {r s : ℕ} (hrs : r ≤ s) : f05Prefix f r ≤ f05Prefix f s :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hrs) (fun i _ _ => hf i)

private theorem f05Prefix_succ (f : ℕ → ℚ) (r : ℕ) :
    f05Prefix f (r+1) = f05Prefix f r + f r :=
  Finset.sum_range_succ f r

private theorem f05Prefix_shift {A B : ℕ → ℚ} (step : ∀ i, B (i+1) = A i) (r : ℕ) :
    f05Prefix B (r+1) = B 0 + f05Prefix A r := by
  unfold f05Prefix
  rw [Finset.sum_range_succ', add_comm]
  simp_rw [step]

private theorem f05Prefix_ratio {A B : ℕ → ℚ}
    (order : ∀ i j, i ≤ j → B i * A j ≤ A i * B j)
    (r s : ℕ) (hrs : r ≤ s) :
    f05Prefix B r * f05Prefix A s ≤ f05Prefix A r * f05Prefix B s := by
  let p := Finset.range r
  let q := Finset.range s \ p
  have part : q ∪ p = Finset.range s :=
    Finset.sdiff_union_of_subset (Finset.range_mono hrs)
  have hd : Disjoint q p := Finset.sdiff_disjoint
  change (∑ i ∈ p, B i) * (∑ i ∈ Finset.range s, A i) ≤
    (∑ i ∈ p, A i) * (∑ i ∈ Finset.range s, B i)
  rw [← part, Finset.sum_union hd, Finset.sum_union hd, mul_add, mul_add]
  have h : (∑ i ∈ p, B i) * (∑ j ∈ q, A j) ≤
      (∑ i ∈ p, A i) * (∑ j ∈ q, B j) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    have hi' := Finset.mem_range.mp hi
    have hj' := (Finset.mem_sdiff.mp hj).2
    exact order i j (by
      change j ∉ Finset.range r at hj'
      rw [Finset.mem_range, not_lt] at hj'
      omega)
  linarith only [h]

private theorem f05Prefix_shift_ratio {A B : ℕ → ℚ} (hA : ∀ i, 0 ≤ A i)
    (hB0 : 0 ≤ B 0) (step : ∀ i, B (i+1) = A i)
    (i c : ℕ) (hi : i ≤ c) :
    f05Prefix A i * f05Prefix B (c+1) ≤ f05Prefix B (i+1) * f05Prefix A (c+1) := by
  rw [f05Prefix_shift step c, f05Prefix_shift step i, mul_add, add_mul]
  have h₁ := mul_le_mul_of_nonneg_left
    (f05Prefix_mono hA (show c ≤ c+1 by omega))
    (show 0 ≤ f05Prefix A i from Finset.sum_nonneg (fun j _ => hA j))
  have h₂ := mul_le_mul_of_nonneg_left
    (f05Prefix_mono hA (show i ≤ c+1 by omega)) hB0
  linarith only [h₁, h₂]

/-- Compare densities in adjacent slices of a product with one chain.
The upper weights are the lower weights shifted right by one except at
the left end. The ratio ordering permits a transport that stays in place
or moves down exactly one position. No positive layer size is assumed. -/
public theorem f05ChainSlice_density {A B u v : ℕ → ℚ} (c : ℕ)
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (step : ∀ i, B (i+1) = A i)
    (order : ∀ i j, i ≤ j → B i * A j ≤ A i * B j)
    (stay : ∀ i ≤ c, 0 < A i → 0 < B i → u i ≤ v i)
    (down : ∀ i ≤ c, 0 < i → 0 < B i → u i ≤ v (i-1)) :
    (∑ i ∈ Finset.range (c+1), B i * u i) * (∑ i ∈ Finset.range (c+1), A i) ≤
      (∑ i ∈ Finset.range (c+1), A i * v i) * (∑ i ∈ Finset.range (c+1), B i) := by
  let a := f05Prefix A (c+1)
  let b := f05Prefix B (c+1)
  let m (i : ℕ) := f05Prefix A i * b - f05Prefix B i * a
  have hm0 : m 0 = 0 := by simp [m, f05Prefix]
  have hmend : m (c+1) = 0 := by dsimp [m, a, b]; ring
  have hmn (i : ℕ) (hi : i ≤ c+1) : 0 ≤ m i :=
    sub_nonneg.mpr (f05Prefix_ratio order i (c+1) hi)
  have hmb (i : ℕ) (hi : i ≤ c) : m i ≤ B i * a := by
    have h := f05Prefix_shift_ratio hA (hB 0) step i c hi
    rw [f05Prefix_succ B i, add_mul] at h
    change f05Prefix A i * b ≤ f05Prefix B i * a + B i * a at h
    dsimp [m]
    linarith only [h]
  have hbalance (i : ℕ) : B i * a - m i + m (i+1) = A i * b := by
    dsimp only [m]
    rw [f05Prefix_succ, f05Prefix_succ]
    ring
  have hterm (i : ℕ) (hi : i ≤ c) :
      B i * a * u i ≤ (B i * a - m i) * v i + m i * v (i-1) := by
    have hstay : 0 ≤ B i * a - m i := sub_nonneg.mpr (hmb i hi)
    have hd : m i * u i ≤ m i * v (i-1) := by
      rcases (hmn i (by omega)).eq_or_lt with he | hp
      · simp only [← he, zero_mul, le_refl]
      · have hi0 : 0 < i := by
          by_contra hn
          have he : i = 0 := by omega
          subst i
          rw [hm0] at hp
          exact lt_irrefl _ hp
        have hbi : 0 < B i := by
          by_contra hn
          have he : B i = 0 := le_antisymm (le_of_not_gt hn) (hB i)
          have hd := hmb i hi
          rw [he, zero_mul] at hd
          exact (not_lt_of_ge hd) hp
        exact mul_le_mul_of_nonneg_left (down i hi hi0 hbi) hp.le
    have hs : (B i * a - m i) * u i ≤ (B i * a - m i) * v i := by
      rcases hstay.eq_or_lt with he | hp
      · simp only [← he, zero_mul, le_refl]
      · have hai : 0 < A i := by
          by_contra hn
          have he : A i = 0 := le_antisymm (le_of_not_gt hn) (hA i)
          have hb := hbalance i
          rw [he, zero_mul] at hb
          linarith only [hp, hb, hmn (i+1) (by omega)]
        have hbi : 0 < B i := by
          by_contra hn
          have he : B i = 0 := le_antisymm (le_of_not_gt hn) (hB i)
          rw [he, zero_mul] at hp
          linarith only [hp, hmn i (by omega)]
        exact mul_le_mul_of_nonneg_left (stay i hi hai hbi) hp.le
    have h := add_le_add hs hd
    have he : (B i * a - m i) * u i + m i * u i = B i * a * u i := by ring
    exact he ▸ h
  have hshift : (∑ i ∈ Finset.range (c+1), m i * v (i-1)) =
      ∑ i ∈ Finset.range (c+1), m (i+1) * v i := by
    rw [Finset.sum_range_succ' (f := fun i => m i * v (i-1)),
      Finset.sum_range_succ (f := fun i => m (i+1) * v i)]
    simp only [hm0, zero_mul, add_zero, hmend, Nat.add_sub_cancel]
  change (∑ i ∈ Finset.range (c+1), B i * u i) * a ≤
    (∑ i ∈ Finset.range (c+1), A i * v i) * b
  rw [Finset.sum_mul, Finset.sum_mul]
  calc
    _ = ∑ i ∈ Finset.range (c+1), B i * a * u i := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i ∈ Finset.range (c+1), ((B i * a - m i) * v i + m i * v (i-1)) :=
      Finset.sum_le_sum (fun i hi => hterm i (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi))
    _ = ∑ i ∈ Finset.range (c+1), ((B i * a - m i) * v i + m (i+1) * v i) := by
      simp only [Finset.sum_add_distrib, hshift]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← add_mul, hbalance]
      ring

#print axioms f05ChainSlice_density

private noncomputable def f05WeightQ (cap : F06Exponent n) (d : ℤ) : ℚ :=
  f05LayerWeightInt cap d

private theorem f05WeightQ_nonneg (cap : F06Exponent n) (d : ℤ) :
    0 ≤ f05WeightQ cap d := by
  unfold f05WeightQ f05LayerWeightInt
  split
  · exact_mod_cast (Nat.zero_le (Fintype.card (F06LayerIndex cap d.toNat)))
  · simp

private theorem f05WeightQ_at_slice (cap : F06Exponent n) (j : Fin n)
    (c d i : ℕ) (hc : cap j = 0) (hi : i ≤ c) :
    f05WeightQ cap ((d : ℤ)-i) =
      (((Finset.univ : Finset (F06LayerIndex (cap + Finsupp.single j c) d)).filter
          (fun b => b.val j = i)).card : ℚ) := by
  unfold f05WeightQ f05LayerWeightInt
  rw [f05CoordinateSlice_width_sub cap j c i d hi hc]
  by_cases hd : i ≤ d
  · rw [ite_eq_left hd, ite_eq_left (by omega : 0 ≤ (d : ℤ)-i),
      show ((d : ℤ)-i).toNat = d-i by omega]
    push_cast
    rfl
  · rw [ite_eq_right hd, ite_eq_right (by omega : ¬ 0 ≤ (d : ℤ)-i)]
    simp

private theorem f05Coordinate_sum_count (cap : F06Exponent n) (j : Fin n) (c d : ℕ)
    (hc : cap j = 0) (X : Finset (F06LayerIndex (cap + Finsupp.single j c) d)) :
    (∑ i ∈ Finset.range (c+1), ((X.filter (fun e => e.val j = i)).card : ℚ)) = (X.card : ℚ) := by
  have h := Finset.sum_card_fiberwise_eq_card_filter X (Finset.range (c+1)) (fun a => a.val j)
  rw [Finset.filter_true_of_mem] at h
  · exact_mod_cast h
  · intro e _
    have he := ((f06MemSupport _ _ _).mp e.property).1 j
    have he' : e.val j ≤ c := by
      simpa only [Finsupp.add_apply, Finsupp.single_eq_same, hc, zero_add] using he
    exact Finset.mem_range.mpr (by omega)

private theorem f05Slice_mul_density (cap : F06Exponent n) (j : Fin n) (c d i : ℕ)
    (hc : cap j = 0) (hi : i ≤ c) (X : Finset (F06LayerIndex (cap + Finsupp.single j c) d)) :
    let a := f05WeightQ cap ((d : ℤ)-i)
    let p := ((X.filter (fun e => e.val j = i)).card : ℚ)
    a * (p / a) = p := by
  dsimp only
  set a := f05WeightQ cap ((d : ℤ)-i)
  by_cases ha : a = 0
  · have hp := Finset.card_le_card (show
          X.filter (fun e => e.val j = i) ⊆ Finset.univ.filter (fun e => e.val j = i) from
        Finset.filter_subset_filter _ (Finset.subset_univ X))
    have hp' : ((X.filter (fun e => e.val j = i)).card : ℚ) ≤ a := by
      dsimp only [a]
      rw [f05WeightQ_at_slice cap j c d i hc hi]
      exact_mod_cast hp
    rw [ha] at hp' ⊢
    simp only [zero_mul]
    exact le_antisymm (by positivity) hp'
  · exact mul_div_cancel₀ _ ha

/-- Adjoining a single chain preserves normalized divisor matching:
apply the weighted two-position transport to the actual degree slices. -/
public theorem f05NormalizedDivisorShadows_add_single (cap : F06Exponent n) (j : Fin n)
    (c : ℕ) (hc : cap j = 0) (base : F05NormalizedDivisorShadows cap) :
    F05NormalizedDivisorShadows (cap + Finsupp.single j c) := by
  classical
  intro d S
  let big := cap + Finsupp.single j c
  let U := f05DivisorShadow big d S
  let A (i : ℕ) := f05WeightQ cap ((d : ℤ)-i)
  let B (i : ℕ) := f05WeightQ cap ((d+1 : ℤ)-i)
  let Q (i : ℕ) := ((S.filter (fun e => e.val j = i)).card : ℚ)
  let R (i : ℕ) := ((U.filter (fun e => e.val j = i)).card : ℚ)
  let u (i : ℕ) := Q i / B i
  let v (i : ℕ) := R i / A i
  have hstep (i : ℕ) : B (i+1) = A i := by
    dsimp [A, B]
    rw [show (d : ℤ)+1-((i : ℤ)+1) = (d : ℤ)-i by omega]
  have order (i k : ℕ) (hik : i ≤ k) : B i * A k ≤ A i * B k := by
    have h := f05LayerWeightInt_orderTwo cap 0 1 ((d : ℤ)+1-k) ((d : ℤ)+1-i)
      (by omega) (by omega)
    rw [sub_zero, sub_zero, show (d : ℤ)+1-k-1 = (d : ℤ)-k by omega,
      show (d : ℤ)+1-i-1 = (d : ℤ)-i by omega,
      mul_comm (f05LayerWeightInt cap ((d : ℤ)+1-k))] at h
    dsimp [A, B, f05WeightQ]
    exact_mod_cast h
  have nonempty_index (e i : ℕ) (h : 0 < f05WeightQ cap ((e : ℤ)-i)) : i ≤ e := by
    by_contra hh
    unfold f05WeightQ f05LayerWeightInt at h
    rw [ite_eq_right (by omega : ¬ 0 ≤ (e : ℤ)-i)] at h
    exact (lt_irrefl (0 : ℚ)) h
  have stay (i : ℕ) (hic : i ≤ c) (ha : 0 < A i) (hb : 0 < B i) : u i ≤ v i := by
    have hd := nonempty_index d i ha
    change Q i / B i ≤ R i / A i
    apply (div_le_div_iff₀ hb ha).2
    have h := f05Chain_shadow_sameSlice cap j c d i hc hic hd base S
    dsimp only at h
    dsimp [A, B, Q, R, U]
    rw [f05WeightQ_at_slice cap j c d i hc hic]
    rw [show (d : ℤ)+1-(i : ℤ) = (↑(d+1) : ℤ)-i by omega,
      f05WeightQ_at_slice cap j c (d+1) i hc hic]
    exact_mod_cast h
  have down (i : ℕ) (hic : i ≤ c) (hi : 0 < i) (hb : 0 < B i) : u i ≤ v (i-1) := by
    obtain ⟨k, rfl⟩ : ∃ k, i = k+1 := ⟨i-1, by omega⟩
    rw [Nat.add_sub_cancel]
    change Q (k+1) / B (k+1) ≤ R k / A k
    rw [hstep]
    have hd : k ≤ d := by
      have hx := nonempty_index d k (show 0 < A k from hstep k ▸ hb)
      exact hx
    apply div_le_div_of_nonneg_right _ (show 0 ≤ A k from f05WeightQ_nonneg _ _)
    have h := f05Chain_shadow_nextSlice cap j c d k hc hic hd S
    dsimp only [Q, R, U]
    exact_mod_cast h
  have h := f05ChainSlice_density c
    (fun i => f05WeightQ_nonneg cap ((d : ℤ)-i))
    (fun i => f05WeightQ_nonneg cap ((d+1 : ℤ)-i)) hstep order stay down
  have hQ : (∑ i ∈ Finset.range (c+1), B i * u i) = (S.card : ℚ) := by
    rw [← f05Coordinate_sum_count cap j c (d+1) hc S]
    apply Finset.sum_congr rfl
    intro i hi
    exact f05Slice_mul_density cap j c (d+1) i hc (by simpa using hi) S
  have hR : (∑ i ∈ Finset.range (c+1), A i * v i) = (U.card : ℚ) := by
    rw [← f05Coordinate_sum_count cap j c d hc U]
    apply Finset.sum_congr rfl
    intro i hi
    exact f05Slice_mul_density cap j c d i hc (by simpa using hi) U
  have hA : (∑ i ∈ Finset.range (c+1), A i) = (Fintype.card (F06LayerIndex big d) : ℚ) := by
    rw [← Finset.card_univ, ← f05Coordinate_sum_count cap j c d hc Finset.univ]
    apply Finset.sum_congr rfl
    intro i hi
    exact f05WeightQ_at_slice cap j c d i hc (by simpa using hi)
  have hB : (∑ i ∈ Finset.range (c+1), B i) = (Fintype.card (F06LayerIndex big (d+1)) : ℚ) := by
    rw [← Finset.card_univ, ← f05Coordinate_sum_count cap j c (d+1) hc Finset.univ]
    apply Finset.sum_congr rfl
    intro i hi
    exact f05WeightQ_at_slice cap j c (d+1) i hc (by simpa using hi)
  rw [hQ, hR, hA, hB] at h
  exact_mod_cast h

/-- Every capped monomial box has normalized matching between adjacent
degree layers; no restriction on the number or sizes of its chains. -/
public theorem f05NormalizedDivisorShadows_all (cap : F06Exponent n) :
    F05NormalizedDivisorShadows cap := by
  classical
  induction cap using Finsupp.induction with
  | zero =>
    intro d S
    have hempty : IsEmpty (F06LayerIndex (0 : F06Exponent n) (d+1)) := ⟨fun e => by
      obtain ⟨hcap, hw⟩ := (f06MemSupport _ _ _).mp e.property
      have he : e.val = 0 := le_antisymm hcap (by intro j; exact Nat.zero_le _)
      simp [he, f06Weight] at hw⟩
    have hS : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x _
      exact hempty.false x
    rw [hS, Finset.card_empty, Nat.zero_mul]
    exact Nat.zero_le _
  | single_add j c cap hj _ ih =>
    rw [add_comm]
    exact f05NormalizedDivisorShadows_add_single cap j c (Finsupp.notMem_support_iff.mp hj) ih

/-- Equation (184), proved for one-step coordinate shortening in the
cross-multiplied form, also valid when either layer is empty. -/
public theorem f05CoordinateRank_normalized {K : Type*} [Field K]
    (baseCap : F06Exponent n) (j : Fin n) (hbase : baseCap j = 0)
    (w : MvPolynomial (Fin n) K) (c d u : Nat) (hw : w.IsHomogeneous u) :
    let short := baseCap + Finsupp.single j c
    let original := baseCap + Finsupp.single j (c+1)
    (f06LayerProductMatrix short d (d+u) w).rank * Fintype.card (F06LayerIndex original d) ≤
      (f06LayerProductMatrix original d (d+u) w).rank * Fintype.card (F06LayerIndex short d) :=
  f05CoordinateRank_normalized_of_baseMatching baseCap j hbase w c d u hw
    (f05NormalizedDivisorShadows_all baseCap)

private theorem f05CoordinateLayer_card_mono (baseCap : F06Exponent n) (j : Fin n)
    (d : ℕ) : Monotone (fun c : ℕ => Fintype.card (F06LayerIndex
      (baseCap + Finsupp.single j c) d)) := by
  apply monotone_nat_of_le_succ
  intro c
  exact Fintype.card_le_of_injective _ (f05IncludeShortenedLayer baseCap j c d).injective

/-- Repeated coordinate shortening, including the empty-layer case. The
target and source use the same homogeneous polynomial, so both matrices
represent multiplication by its images in the corresponding quotients. -/
public theorem f05CoordinateRank_normalized_of_le {K : Type*} [Field K]
    (baseCap : F06Exponent n) (j : Fin n) (hbase : baseCap j = 0)
    (w : MvPolynomial (Fin n) K) (c C d u : ℕ) (hcap : c ≤ C) (hw : w.IsHomogeneous u) :
    let short := baseCap + Finsupp.single j c
    let original := baseCap + Finsupp.single j C
    (f06LayerProductMatrix short d (d+u) w).rank * Fintype.card (F06LayerIndex original d) ≤
      (f06LayerProductMatrix original d (d+u) w).rank * Fintype.card (F06LayerIndex short d) := by
  let h (t : ℕ) := Fintype.card (F06LayerIndex (baseCap + Finsupp.single j t) d)
  let r (t : ℕ) := (f06LayerProductMatrix (baseCap + Finsupp.single j t) d (d+u) w).rank
  change r c * h C ≤ r C * h c
  induction C, hcap using Nat.le_induction with
  | base => exact le_rfl
  | succ C hc ih =>
    have hstep : r C * h (C+1) ≤ r (C+1) * h C :=
      f05CoordinateRank_normalized baseCap j hbase w C d u hw
    by_cases hC : 0 < h C
    · apply Nat.le_of_mul_le_mul_right (c := h C) _ hC
      calc
        r c * h (C+1) * h C = (r c * h C) * h (C+1) := by ring
        _ ≤ (r C * h c) * h (C+1) := Nat.mul_le_mul_right _ ih
        _ = (r C * h (C+1)) * h c := by ring
        _ ≤ (r (C+1) * h C) * h c := Nat.mul_le_mul_right _ hstep
        _ = _ := by ring
    · have hzero : h c = 0 := by
        have hmono : h c ≤ h C := f05CoordinateLayer_card_mono baseCap j d hc
        omega
      have hr : r c = 0 := by
        apply Nat.eq_zero_of_le_zero
        calc
          r c ≤ h c := Matrix.rank_le_card_width _
          _ = 0 := hzero
      rw [hr, hzero, zero_mul, mul_zero]

#print axioms f05NormalizedDivisorShadows_all
#print axioms f05CoordinateRank_normalized
#print axioms f05CoordinateRank_normalized_of_le

end PublicationFormalization.H1053
