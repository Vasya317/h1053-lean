module

public import PublicationFormalization.H1053.F05NormalizedRank
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace PublicationFormalization.H1053

/-- Nonnegative two-by-two minors for a translation-invariant kernel. -/
@[expose] public def F05ToeplitzOrderTwo (f : ℤ → ℤ) : Prop :=
  ∀ x₁ x₂ y₁ y₂ : ℤ, x₁ ≤ x₂ → y₁ ≤ y₂ →
    f (y₂-x₁) * f (y₁-x₂) ≤ f (y₁-x₁) * f (y₂-x₂)

/-- Composition preserves the two-by-two inequalities. Expanding twice
the determinant pairs the two orientations of every intermediate pair. -/
private theorem f05SumKernel_orderTwo
    (s : Finset ℤ) (a b c d : ℤ → ℤ)
    (hab : ∀ u v : ℤ, u ≤ v → a v * b u ≤ a u * b v)
    (hcd : ∀ u v : ℤ, u ≤ v → c v * d u ≤ c u * d v) :
    (∑ u ∈ s, a u * d u) * (∑ v ∈ s, b v * c v) ≤
      (∑ u ∈ s, a u * c u) * (∑ v ∈ s, b v * d v) := by
  let k (u v : ℤ) := a u * c u * (b v * d v) - a u * d u * (b v * c v)
  have hk (u v : ℤ) : 0 ≤ k u v + k v u := by
    have heq : k u v + k v u =
        (a u * b v - a v * b u) * (c u * d v - c v * d u) := by dsimp [k]; ring
    rw [heq]
    rcases le_total u v with huv | hvu
    · exact mul_nonneg (sub_nonneg.mpr (hab u v huv)) (sub_nonneg.mpr (hcd u v huv))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hab v u hvu))
        (sub_nonpos.mpr (hcd v u hvu))
  have hsum : 0 ≤ ∑ u ∈ s, ∑ v ∈ s, (k u v + k v u) :=
    Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ => hk u v))
  simp_rw [Finset.sum_add_distrib] at hsum
  have hswap : (∑ u ∈ s, ∑ v ∈ s, k v u) = ∑ u ∈ s, ∑ v ∈ s, k u v :=
    Finset.sum_comm
  rw [hswap] at hsum
  have hdiff : (∑ u ∈ s, ∑ v ∈ s, k u v) =
      (∑ u ∈ s, a u * c u) * (∑ v ∈ s, b v * d v) -
      (∑ u ∈ s, a u * d u) * (∑ v ∈ s, b v * c v) := by
    simp only [k, Finset.sum_sub_distrib, Finset.sum_mul_sum]
  rw [hdiff] at hsum
  omega

private def f05WindowKernel (m t : ℤ) : ℤ :=
  if 0 ≤ t ∧ t ≤ m then 1 else 0

private theorem f05WindowKernel_orderTwo (m : ℤ) :
    F05ToeplitzOrderTwo (f05WindowKernel m) := by
  intro x₁ x₂ y₁ y₂ hx hy
  have hn (t : ℤ) : 0 ≤ f05WindowKernel m t := by
    unfold f05WindowKernel
    split <;> omega
  by_cases h₁ : 0 ≤ y₂-x₁ ∧ y₂-x₁ ≤ m
  · by_cases h₂ : 0 ≤ y₁-x₂ ∧ y₁-x₂ ≤ m
    · have h₃ : 0 ≤ y₁-x₁ ∧ y₁-x₁ ≤ m := by omega
      have h₄ : 0 ≤ y₂-x₂ ∧ y₂-x₂ ≤ m := by omega
      simp only [f05WindowKernel, ite_eq_left h₁, ite_eq_left h₂, ite_eq_left h₃,
        ite_eq_left h₄, le_refl]
    · rw [show f05WindowKernel m (y₁-x₂) = 0 by exact ite_eq_right h₂, mul_zero]
      exact mul_nonneg (hn _) (hn _)
  · rw [show f05WindowKernel m (y₂-x₁) = 0 by exact ite_eq_right h₁, zero_mul]
    exact mul_nonneg (hn _) (hn _)

/-- Adjoining one bounded coordinate amounts to summing over an integer
interval. The interval may extend past the support of the old weights. -/
@[expose] public def f05WindowSum (m : ℤ) (f : ℤ → ℤ) (t : ℤ) : ℤ :=
  ∑ i ∈ Finset.Icc 0 m, f (t-i)

private theorem f05WindowSum_shift (m : ℤ) (f : ℤ → ℤ) (x y : ℤ) :
    f05WindowSum m f (y-x) = ∑ z ∈ Finset.Icc x (x+m), f (y-z) := by
  unfold f05WindowSum
  refine Finset.sum_bij (fun i _ => x+i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    omega
  · intro i _ j _ hij
    omega
  · intro z hz
    simp only [Finset.mem_Icc] at hz
    refine ⟨z-x, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩ <;> omega
  · intro i _
    rw [show y-x-i = y-(x+i) by omega]

private theorem f05WindowSum_on_interval (m : ℤ) (f : ℤ → ℤ) (x y : ℤ)
    (s : Finset ℤ) (hs : Finset.Icc x (x+m) ⊆ s) :
    f05WindowSum m f (y-x) = ∑ z ∈ s, f05WindowKernel m (z-x) * f (y-z) := by
  rw [f05WindowSum_shift]
  calc
    _ = ∑ z ∈ Finset.Icc x (x+m), f05WindowKernel m (z-x) * f (y-z) := by
      apply Finset.sum_congr rfl
      intro z hz
      have h := Finset.mem_Icc.mp hz
      have hwindow : 0 ≤ z-x ∧ z-x ≤ m := by omega
      simp only [f05WindowKernel, ite_eq_left hwindow, one_mul]
    _ = _ := Finset.sum_subset hs (by
      intro z _ hz
      have hwindow : ¬ (0 ≤ z-x ∧ z-x ≤ m) := by
        intro h
        exact hz (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      simp only [f05WindowKernel, ite_eq_right hwindow, zero_mul])

/-- Convolution with the all-one coefficient string of a single capped
coordinate preserves order-two Toeplitz positivity. -/
public theorem f05WindowSum_orderTwo (m : ℤ) (f : ℤ → ℤ)
    (hf : F05ToeplitzOrderTwo f) : F05ToeplitzOrderTwo (f05WindowSum m f) := by
  intro x₁ x₂ y₁ y₂ hx hy
  let s := Finset.Icc x₁ (x₂+m)
  have hs₁ : Finset.Icc x₁ (x₁+m) ⊆ s := by
    intro z hz
    have h := Finset.mem_Icc.mp hz
    exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩
  have hs₂ : Finset.Icc x₂ (x₂+m) ⊆ s := by
    intro z hz
    have h := Finset.mem_Icc.mp hz
    exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
  rw [f05WindowSum_on_interval m f x₁ y₂ s hs₁,
      f05WindowSum_on_interval m f x₂ y₁ s hs₂,
      f05WindowSum_on_interval m f x₁ y₁ s hs₁,
      f05WindowSum_on_interval m f x₂ y₂ s hs₂]
  exact f05SumKernel_orderTwo s _ _ _ _
    (fun u v huv => f05WindowKernel_orderTwo m x₁ x₂ u v hx huv)
    (fun u v huv => by simpa only [mul_comm (f (y₁-v))] using hf u v y₁ y₂ huv hy)

/-- Size of the monomial layer with zero padding at negative indices. -/
@[expose] public noncomputable def f05LayerWeightInt (cap : F06Exponent n) (t : ℤ) : ℤ :=
  if 0 ≤ t then (Fintype.card (F06LayerIndex cap t.toNat) : ℤ) else 0

private theorem f05LayerWeightInt_add_single (cap : F06Exponent n) (j : Fin n)
    (c : ℕ) (hc : cap j = 0) :
    f05LayerWeightInt (cap + Finsupp.single j c) = f05WindowSum c (f05LayerWeightInt cap) := by
  classical
  funext t
  by_cases ht : 0 ≤ t
  · let D := F06LayerIndex (cap + Finsupp.single j c) t.toNat
    let degreeJ (e : D) : ℤ := e.val j
    let interval := Finset.Icc (0 : ℤ) (c : ℤ)
    have hall : ∀ e : D, degreeJ e ∈ interval := by
      intro e
      have h := ((f06MemSupport _ _ _).mp e.property).1 j
      have hle : e.val j ≤ c := by simpa only [Finsupp.add_apply, Finsupp.single_eq_same,
        hc, zero_add] using h
      exact Finset.mem_Icc.mpr ⟨Int.natCast_nonneg _, by
        change (e.val j : ℤ) ≤ (c : ℤ)
        exact_mod_cast hle⟩
    have hs := Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset D) interval degreeJ
    rw [Finset.filter_true_of_mem (fun e _ => hall e)] at hs
    have fiber (i : ℤ) (hi : i ∈ interval) :
        ((Finset.univ : Finset D).filter (fun e => degreeJ e = i)).card =
          if i ≤ t then Fintype.card (F06LayerIndex cap (t-i).toNat) else 0 := by
      have hi' := Finset.mem_Icc.mp hi
      have hcast : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi'.1
      have hbound : i.toNat ≤ c := by omega
      have heq : (fun e : D => degreeJ e = i) = fun e => e.val j = i.toNat := by
        funext e
        apply propext
        change ((e.val j : ℤ) = i) ↔ e.val j = i.toNat
        omega
      simp only [heq]
      rw [f05CoordinateSlice_width_sub cap j c i.toNat t.toNat hbound hc]
      by_cases hit : i ≤ t
      · rw [ite_eq_left hit, ite_eq_left (show i.toNat ≤ t.toNat by omega),
          show t.toNat-i.toNat = (t-i).toNat by omega]
      · rw [ite_eq_right hit, ite_eq_right (show ¬ i.toNat ≤ t.toNat by omega)]
    rw [f05LayerWeightInt, ite_eq_left ht, f05WindowSum]
    change ((Fintype.card D : ℕ) : ℤ) = ∑ i ∈ interval, f05LayerWeightInt cap (t-i)
    rw [← Finset.card_univ, ← hs, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [fiber i hi, f05LayerWeightInt]
    by_cases hit : i ≤ t
    · rw [ite_eq_left hit, ite_eq_left (sub_nonneg.mpr hit)]
    · rw [ite_eq_right hit, Nat.cast_zero, ite_eq_right (by omega : ¬ 0 ≤ t-i)]
  · rw [f05LayerWeightInt, ite_eq_right ht, f05WindowSum]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    rw [f05LayerWeightInt, ite_eq_right (by omega : ¬ 0 ≤ t-i)]

private theorem f05LayerWeightInt_zero (n : ℕ) :
    f05LayerWeightInt (0 : F06Exponent n) = f05WindowKernel 0 := by
  classical
  funext t
  by_cases ht : 0 ≤ t
  · rw [f05LayerWeightInt, ite_eq_left ht]
    have hzero (e : F06LayerIndex (0 : F06Exponent n) t.toNat) : e.val = 0 :=
      le_antisymm ((f06MemSupport _ _ _).mp e.property).1 (by intro i; exact Nat.zero_le _)
    by_cases h : t = 0
    · subst t
      let z : F06LayerIndex (0 : F06Exponent n) (0 : ℤ).toNat :=
        ⟨0, (f06MemSupport _ _ _).mpr ⟨le_rfl, by simp [f06Weight]⟩⟩
      have he : Unique (F06LayerIndex (0 : F06Exponent n) (0 : ℤ).toNat) :=
        { default := z, uniq := fun e => Subtype.ext (hzero e) }
      rw [@Fintype.card_unique _ he _]
      rfl
    · have he : IsEmpty (F06LayerIndex (0 : F06Exponent n) t.toNat) := ⟨fun e => by
        have hd := ((f06MemSupport _ _ _).mp e.property).2
        rw [hzero e] at hd
        simp [f06Weight] at hd
        omega⟩
      rw [Fintype.card_eq_zero_iff.mpr he, Nat.cast_zero, f05WindowKernel, ite_eq_right (by omega)]
  · rw [f05LayerWeightInt, ite_eq_right ht, f05WindowKernel, ite_eq_right (by omega)]

public theorem f05LayerWeightInt_orderTwo (cap : F06Exponent n) :
    F05ToeplitzOrderTwo (f05LayerWeightInt cap) := by
  classical
  induction cap using Finsupp.induction with
  | zero =>
    rw [f05LayerWeightInt_zero]
    exact f05WindowKernel_orderTwo 0
  | single_add j c cap hj _ ih =>
    rw [add_comm, f05LayerWeightInt_add_single cap j c (Finsupp.notMem_support_iff.mp hj)]
    exact f05WindowSum_orderTwo c _ ih

/-- The actual capped monomial layer sizes are log-concave. This does not
assume any matching property of the layers or any bound on the caps. -/
public theorem f05Layer_card_logConcave (cap : F06Exponent n) (t : ℕ) (ht : 0 < t) :
    Fintype.card (F06LayerIndex cap (t-1)) * Fintype.card (F06LayerIndex cap (t+1)) ≤
      Fintype.card (F06LayerIndex cap t) * Fintype.card (F06LayerIndex cap t) := by
  have h := f05LayerWeightInt_orderTwo cap 0 1 (t : ℤ) (t+1) (by omega) (by omega)
  rw [sub_zero, sub_zero, add_sub_cancel_right,
    mul_comm (f05LayerWeightInt cap (t+1))] at h
  have hval (u : ℕ) : f05LayerWeightInt cap (u : ℤ) =
      (Fintype.card (F06LayerIndex cap u) : ℤ) := by
    rw [f05LayerWeightInt, ite_eq_left (Int.natCast_nonneg _), Int.toNat_natCast]
  rw [show (t : ℤ)-1 = ((t-1 : ℕ) : ℤ) by omega,
    show (t : ℤ)+1 = ((t+1 : ℕ) : ℤ) by omega, hval, hval, hval] at h
  exact_mod_cast h

/-- For the normalized rank inequality (184), the actual slice widths
are log-concave and have no internal zeros. Only the matching inequality
for the surviving standard monomials remains an explicit premise. -/
public theorem f05CoordinateRank_normalized_of_sliceMatching {K : Type*} [Field K]
    (baseCap : F06Exponent n) (j : Fin n) (hbase : baseCap j = 0)
    (w : MvPolynomial (Fin n) K) (c d u : Nat) (hw : w.IsHomogeneous u)
    (sliceMatching :
      let short := baseCap + Finsupp.single j c
      let original := baseCap + Finsupp.single j (c+1)
      let o := f05CoordinateMonomialOrder j
      let H := fun i => ((Finset.univ : Finset (F06LayerIndex original d)).filter
        fun a => a.val j = i).card
      let L := fun i => (f05StandardMonomials original o w d).filter (fun a => a.val j = i)
      let kept := (f05StandardMonomials short o w d).map (f05IncludeShortenedLayer baseCap j c d)
      ∀ i < c+1, (L i ∩ kept).card * H (i+1) ≤ H i * (L (i+1)).card) :
    let short := baseCap + Finsupp.single j c
    let original := baseCap + Finsupp.single j (c+1)
    (f06LayerProductMatrix short d (d+u) w).rank * Fintype.card (F06LayerIndex original d) ≤
      (f06LayerProductMatrix original d (d+u) w).rank * Fintype.card (F06LayerIndex short d) :=
  f05CoordinateRank_normalized_of_sliceLogConcaveMatching baseCap j hbase w c d u hw
    ⟨f05CoordinateSlice_width_logConcave baseCap j (c+1) d hbase
        (f05Layer_card_logConcave baseCap), sliceMatching⟩

#print axioms f05WindowSum_orderTwo
#print axioms f05Layer_card_logConcave
#print axioms f05CoordinateRank_normalized_of_sliceMatching

private noncomputable def f05CoordinateSliceLiftAtDegree (cap : F06Exponent n)
    (j : Fin n) (c i d T : Nat) (hi : i ≤ c) (hT : d+i = T)
    (e : F06LayerIndex cap d) : F06LayerIndex (cap + Finsupp.single j c) T := by
  subst T
  exact f05CoordinateSliceLift cap j c i d hi e

private theorem f05CoordinateSliceLiftAtDegree_val (cap : F06Exponent n)
    (j : Fin n) (c i d T : Nat) (hi : i ≤ c) (hT : d+i = T)
    (e : F06LayerIndex cap d) :
    (f05CoordinateSliceLiftAtDegree cap j c i d T hi hT e).val =
      e.val + Finsupp.single j i := by
  subst T
  rfl

private theorem f05CoordinateSlice_card_atDegree (cap : F06Exponent n)
    (j : Fin n) (c i d T : Nat) (hi : i ≤ c) (hT : d+i = T) (hbase : cap j = 0)
    (A : Finset (F06LayerIndex (cap + Finsupp.single j c) T)) :
    (A.filter (fun b => b.val j = i)).card =
      ((Finset.univ : Finset (F06LayerIndex cap d)).filter
        (fun e => f05CoordinateSliceLiftAtDegree cap j c i d T hi hT e ∈ A)).card := by
  subst T
  exact f05CoordinateSlice_card_of_preimage cap j c i d hi hbase A

/-- The standard-slice inequality in (184) follows from adjacent divisor
matching on the unextended cap. First shift the kept monomials by x_j
using the colon identity, and then take the lower shadow in the base. -/
public theorem f05Coordinate_keptSlice_matching {K : Type*} [Field K]
    (baseCap : F06Exponent n) (j : Fin n) (hbase : baseCap j = 0)
    (w : MvPolynomial (Fin n) K) (c T : Nat) (matching : F05NormalizedDivisorShadows baseCap) :
    let short := baseCap + Finsupp.single j c
    let original := baseCap + Finsupp.single j (c+1)
    let o := f05CoordinateMonomialOrder j
    let H := fun i => ((Finset.univ : Finset (F06LayerIndex original T)).filter
      fun a => a.val j = i).card
    let L := fun i => (f05StandardMonomials original o w T).filter (fun a => a.val j = i)
    let kept := (f05StandardMonomials short o w T).map (f05IncludeShortenedLayer baseCap j c T)
    ∀ i < c+1, (L i ∩ kept).card * H (i+1) ≤ H i * (L (i+1)).card := by
  classical
  dsimp only
  intro i hi
  by_cases hT : i+1 ≤ T
  swap
  · rw [f05CoordinateSlice_width_zero _ j T (i+1) (by omega), Nat.mul_zero]
    exact Nat.zero_le _
  obtain ⟨d, rfl⟩ : ∃ d, T = (d+1)+i := ⟨T-(i+1), by omega⟩
  let T := (d+1)+i
  let short := baseCap + Finsupp.single j c
  let original := baseCap + Finsupp.single j (c+1)
  let o := f05CoordinateMonomialOrder j
  let ShortStd := f05StandardMonomials short o w T
  let LongStd := f05StandardMonomials original o w T
  let inc := f05IncludeShortenedLayer baseCap j c T
  let H (k : Nat) := ((Finset.univ : Finset (F06LayerIndex original T)).filter
    fun a => a.val j = k).card
  let L (k : Nat) := LongStd.filter (fun a => a.val j = k)
  change (L i ∩ ShortStd.map inc).card * H (i+1) ≤ H i * (L (i+1)).card
  have hi' : i ≤ c := by omega
  have hupper : i+1 ≤ c+1 := by omega
  have htotal : d+(i+1) = T := by omega
  let sourceLift : F06LayerIndex baseCap (d+1) → F06LayerIndex short T :=
    f05CoordinateSliceLift baseCap j c i (d+1) hi'
  let high (a : F06LayerIndex baseCap (d+1)) : F06LayerIndex original (T+1) :=
    f05ShortenedCoordinateShift baseCap j c T (sourceLift a)
  let low := f05CoordinateSliceLiftAtDegree baseCap j (c+1) (i+1) d T hupper htotal
  let S := Finset.univ.filter (fun a => sourceLift a ∈ ShortStd)
  have hkept : (L i ∩ ShortStd.map inc).card ≤ S.card := by
    rw [← f05CoordinateSlice_card_of_preimage baseCap j c i (d+1) hi' hbase ShortStd]
    rw [← Finset.card_map inc]
    apply Finset.card_le_card
    intro a ha
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp ha).2
    exact Finset.mem_map.mpr ⟨a', Finset.mem_filter.mpr
      ⟨ha', (Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).2⟩, rfl⟩
  have hhigh (a : F06LayerIndex baseCap (d+1)) :
      (high a).val = a.val + Finsupp.single j (i+1) := by
    change (a.val + Finsupp.single j i) + Finsupp.single j 1 =
      a.val + Finsupp.single j (i+1)
    rw [Finsupp.single_add, add_assoc]
  have hstep := f05StandardSliceMatching_of_lifts baseCap original o w d (T+1) T
    high low (fun e a he => by
      rw [hhigh, f05CoordinateSliceLiftAtDegree_val]
      exact add_le_add_left he _)
    matching S (fun a ha => by
      have ha' := (Finset.mem_filter.mp ha).2
      simp only [ShortStd, f05StandardMonomials_mem] at ha'
      rw [f05StandardMonomials_mem]
      exact ha' ∘ (f05LeadingAnnihilator_coordinateShift_iff baseCap o j
        (f05CoordinateMonomialOrder_least j) w c T (sourceLift a)).mp)
  have hL : (L (i+1)).card =
      (Finset.univ.filter fun a => low a ∈ LongStd).card :=
    f05CoordinateSlice_card_atDegree baseCap j (c+1) (i+1) d T hupper htotal hbase LongStd
  have hHi : H i = Fintype.card (F06LayerIndex baseCap (d+1)) :=
    f05CoordinateSlice_width baseCap j (c+1) i (d+1) (by omega) hbase
  have hHnext : H (i+1) = Fintype.card (F06LayerIndex baseCap d) := by
    change ((Finset.univ : Finset (F06LayerIndex original T)).filter
       (fun a => a.val j = i+1)).card = _
    rw [f05CoordinateSlice_width_sub baseCap j (c+1) (i+1) T hupper hbase,
      ite_eq_left (by omega : i+1 ≤ T), show T-(i+1) = d by omega]
  rw [hHi, hHnext, hL]
  exact (Nat.mul_le_mul_right _ hkept).trans (by simpa only [Nat.mul_comm] using hstep)

/-- The normalized comparison for a one-step shortening of the cap of
an arbitrary coordinate. The only premise beyond the algebraic input
is normalized divisor matching for the base box of the other coordinates. -/
public theorem f05CoordinateRank_normalized_of_baseMatching {K : Type*} [Field K]
    (baseCap : F06Exponent n) (j : Fin n) (hbase : baseCap j = 0)
    (w : MvPolynomial (Fin n) K) (c d u : Nat) (hw : w.IsHomogeneous u)
    (matching : F05NormalizedDivisorShadows baseCap) :
    let short := baseCap + Finsupp.single j c
    let original := baseCap + Finsupp.single j (c+1)
    (f06LayerProductMatrix short d (d+u) w).rank * Fintype.card (F06LayerIndex original d) ≤
      (f06LayerProductMatrix original d (d+u) w).rank * Fintype.card (F06LayerIndex short d) :=
  f05CoordinateRank_normalized_of_sliceMatching baseCap j hbase w c d u hw
    (f05Coordinate_keptSlice_matching baseCap j hbase w c d matching)

#print axioms f05Coordinate_keptSlice_matching
#print axioms f05CoordinateRank_normalized_of_baseMatching

/-- Take a divisor in the base box while keeping the new coordinate
fixed. The resulting shadow has at least the original relative size
between these two ambient coordinate slices. -/
public theorem f05Chain_shadow_sameSlice (cap : F06Exponent n) (j : Fin n) (c d i : ℕ)
    (hc : cap j = 0) (hi : i ≤ c) (hd : i ≤ d)
    (matching : F05NormalizedDivisorShadows cap)
    (S : Finset (F06LayerIndex (cap + Finsupp.single j c) (d+1))) :
    let big := cap + Finsupp.single j c
    let U := f05DivisorShadow big d S
    let slice {k : ℕ} (A : Finset (F06LayerIndex big k)) :=
      (A.filter (fun e => e.val j = i)).card
    slice S * slice (Finset.univ : Finset (F06LayerIndex big d)) ≤
      slice U * slice (Finset.univ : Finset (F06LayerIndex big (d+1))) := by
  classical
  dsimp only
  obtain ⟨a, rfl⟩ : ∃ a, d = a+i := ⟨d-i, by omega⟩
  let big := cap + Finsupp.single j c
  let U := f05DivisorShadow big (a+i) S
  have hh : (a+1)+i = (a+i)+1 := by omega
  let high := f05CoordinateSliceLiftAtDegree cap j c i (a+1) ((a+i)+1) hi hh
  let low := f05CoordinateSliceLift cap j c i a hi
  let Q := (Finset.univ : Finset (F06LayerIndex cap (a+1))).filter (fun e => high e ∈ S)
  let R := (Finset.univ : Finset (F06LayerIndex cap a)).filter (fun e => low e ∈ U)
  change (S.filter (fun e => e.val j = i)).card *
      ((Finset.univ : Finset (F06LayerIndex big (a+i))).filter (fun e => e.val j = i)).card ≤
    (U.filter (fun e => e.val j = i)).card *
      ((Finset.univ : Finset (F06LayerIndex big ((a+i)+1))).filter (fun e => e.val j = i)).card
  rw [f05CoordinateSlice_card_atDegree cap j c i (a+1) ((a+i)+1) hi hh hc S,
    f05CoordinateSlice_width cap j c i a hi hc,
    f05CoordinateSlice_card_of_preimage cap j c i a hi hc U,
    f05CoordinateSlice_card_atDegree cap j c i (a+1) ((a+i)+1) hi hh hc Finset.univ,
    Finset.filter_true_of_mem (fun e _ => Finset.mem_univ (high e)), Finset.card_univ]
  change Q.card * Fintype.card (F06LayerIndex cap a) ≤ R.card * Fintype.card (F06LayerIndex cap (a+1))
  apply (matching a Q).trans
  apply Nat.mul_le_mul_right
  apply Finset.card_le_card
  intro e he
  obtain ⟨t, ht, het⟩ := (f05MemDivisorShadow cap e Q).mp he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, (f05MemDivisorShadow big (low e) S).mpr
    ⟨high t, (Finset.mem_filter.mp ht).2, by
      rw [f05CoordinateSliceLiftAtDegree_val]
      change e.val + Finsupp.single j i ≤ t.val + Finsupp.single j i
      exact add_le_add_left het _⟩⟩

/-- Removing one unit from the distinguished coordinate is an injection
from the upper slice at i+1 into the lower shadow slice at i. -/
public theorem f05Chain_shadow_nextSlice (cap : F06Exponent n) (j : Fin n) (c d i : ℕ)
    (hc : cap j = 0) (hi : i+1 ≤ c) (hd : i ≤ d)
    (S : Finset (F06LayerIndex (cap + Finsupp.single j c) (d+1))) :
    (S.filter (fun e => e.val j = i+1)).card ≤
      ((f05DivisorShadow (cap + Finsupp.single j c) d S).filter (fun e => e.val j = i)).card := by
  classical
  obtain ⟨a, rfl⟩ : ∃ a, d = a+i := ⟨d-i, by omega⟩
  let big := cap + Finsupp.single j c
  let U := f05DivisorShadow big (a+i) S
  have hdeg : a+(i+1) = (a+i)+1 := by omega
  have hi' : i ≤ c := by omega
  let high := f05CoordinateSliceLiftAtDegree cap j c (i+1) a ((a+i)+1) hi hdeg
  let low := f05CoordinateSliceLift cap j c i a hi'
  change (S.filter (fun e => e.val j = i+1)).card ≤ (U.filter (fun e => e.val j = i)).card
  rw [f05CoordinateSlice_card_atDegree cap j c (i+1) a ((a+i)+1) hi hdeg hc S,
    f05CoordinateSlice_card_of_preimage cap j c i a hi' hc U]
  apply Finset.card_le_card
  intro e he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, (f05MemDivisorShadow big (low e) S).mpr
    ⟨high e, (Finset.mem_filter.mp he).2, by
      rw [f05CoordinateSliceLiftAtDegree_val]
      change e.val + Finsupp.single j i ≤ e.val + Finsupp.single j (i+1)
      apply add_le_add_right
      intro k
      by_cases hk : k = j
      · subst k
        simp
      · simp [hk]⟩⟩

#print axioms f05Chain_shadow_sameSlice
#print axioms f05Chain_shadow_nextSlice

end PublicationFormalization.H1053
