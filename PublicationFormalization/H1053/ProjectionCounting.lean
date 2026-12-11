module

public import PublicationFormalization.H1053.DegreeWindow
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators

namespace PublicationFormalization.H1053

/-- All proper shortenings of the chain lengths c, indexed by coordinate and new capacity. -/
public def properChainProjections {ι : Type*} [Fintype ι]
    (c : ι → ℕ) : Finset (Σ _ : ι, ℕ) :=
  Finset.univ.sigma fun i => Finset.range (c i)

public theorem memProperChainProjections {ι : Type*} [Fintype ι]
    (c : ι → ℕ) (q : Σ _ : ι, ℕ) :
    q ∈ properChainProjections c ↔ q.2 < c q.1 := by
  simp [properChainProjections]

/-- Among the proper projections, a vector survives exactly at the indices of (172). -/
public theorem visibleProjections_eq {ι : Type*} [Fintype ι] (c e : ι → ℕ) :
    (properChainProjections c).filter (fun q => e q.1 ≤ q.2) =
      Finset.univ.sigma (fun i => Finset.Ico (e i) (c i)) := by
  ext q
  simp only [properChainProjections, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ,
    Finset.mem_range, Finset.mem_Ico, true_and]
  exact and_comm

/-- Section 214, (173), incidence count for a finite set of monomials of
the same degree. No geometric dimension identity is assumed. -/
public theorem projectionLayerDoubleCount {ι : Type*} [Fintype ι]
    (c : ι → ℕ) (a : ℕ) (s : Finset (ι → ℕ))
    (hCap : ∀ e ∈ s, ∀ i, e i ≤ c i)
    (hGrade : ∀ e ∈ s, (∑ i, e i) = a) :
    (∑ q ∈ properChainProjections c, (s.filter (fun e => e q.1 ≤ q.2)).card) =
      ((∑ i, c i) - a) * s.card := by
  calc
    _ = ∑ q ∈ properChainProjections c, ∑ e ∈ s, (if e q.1 ≤ q.2 then 1 else 0) := by
      simp only [Finset.card_filter]
    _ = ∑ e ∈ s, ∑ q ∈ properChainProjections c, (if e q.1 ≤ q.2 then 1 else 0) :=
      Finset.sum_comm
    _ = ∑ _e ∈ s, ((∑ i, c i) - a) := by
      apply Finset.sum_congr rfl
      intro e he
      rw [← Finset.card_filter, visibleProjections_eq, capacityProjectionCount c e (hCap e he),
        hGrade e he]
    _ = _ := by rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]

/-- The counting part of (173)'s inequality: any bounds on the numbers of
visible selected coordinates give the global weighted bound. Applying this
to algebraic varieties still requires verifying the independent-coordinate
and image-dimension hypotheses. -/
public theorem weightedProjectionLowerBound {ι : Type*} [Fintype ι]
    (c : ι → ℕ) (a : ℕ) (s : Finset (ι → ℕ)) (bounds : (Σ _ : ι, ℕ) → ℕ)
    (hCap : ∀ e ∈ s, ∀ i, e i ≤ c i)
    (hGrade : ∀ e ∈ s, (∑ i, e i) = a)
    (hBounds : ∀ q ∈ properChainProjections c,
      (s.filter (fun e => e q.1 ≤ q.2)).card ≤ bounds q) :
    ((∑ i, c i) - a) * s.card ≤ ∑ q ∈ properChainProjections c, bounds q := by
  rw [← projectionLayerDoubleCount c a s hCap hGrade]
  exact Finset.sum_le_sum hBounds

/-- Exponent vectors of all monomials in degree a in the chain box c. -/
public def boundedMonomialLayer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℕ) (a : ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset (fun i => Finset.range (c i + 1))).filter
    (fun e => (∑ i, e i) = a)

public theorem memBoundedMonomialLayer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c e : ι → ℕ) (a : ℕ) :
    e ∈ boundedMonomialLayer c a ↔ (∀ i, e i ≤ c i) ∧ (∑ i, e i) = a := by
  simp only [boundedMonomialLayer, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff]

/-- Replace just the indicated coordinate by the new capacity. -/
public def shortenedCapacity {ι : Type*} [DecidableEq ι]
    (c : ι → ℕ) (q : Σ _ : ι, ℕ) (i : ι) : ℕ :=
  if i = q.1 then q.2 else c i

public theorem shortenedCapacity_apply {ι : Type*} [DecidableEq ι]
    (c : ι → ℕ) (q : Σ _ : ι, ℕ) (i : ι) :
    shortenedCapacity c q i = if i = q.1 then q.2 else c i := by
  unfold shortenedCapacity
  rfl

public theorem shortenedLayer_eq_filter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℕ) (a : ℕ) (q : Σ _ : ι, ℕ) (hq : q ∈ properChainProjections c) :
    boundedMonomialLayer (shortenedCapacity c q) a =
      (boundedMonomialLayer c a).filter (fun e => e q.1 ≤ q.2) := by
  have ht : q.2 < c q.1 := by
    simpa only [properChainProjections, Finset.mem_sigma, Finset.mem_univ, Finset.mem_range,
      true_and] using hq
  ext e
  simp only [Finset.mem_filter, memBoundedMonomialLayer]
  constructor
  · intro ⟨hc, ha⟩
    have hVisible : e q.1 ≤ q.2 := by simpa [shortenedCapacity] using hc q.1
    refine ⟨⟨?_, ha⟩, hVisible⟩
    intro i
    by_cases hi : i = q.1
    · subst i
      exact hVisible.trans (Nat.le_of_lt ht)
    · simpa [shortenedCapacity, hi] using hc i
  · intro ⟨⟨hc, ha⟩, hVisible⟩
    refine ⟨?_, ha⟩
    intro i
    by_cases hi : i = q.1
    · subst i
      simpa [shortenedCapacity] using hVisible
    · simpa [shortenedCapacity, hi] using hc i

/-- Section 214, (173), the exact identity for the sizes of the monomial
layers in the full chain box and all its proper shortenings. -/
public theorem shortenedLayerCardSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℕ) (a : ℕ) :
    (∑ q ∈ properChainProjections c, (boundedMonomialLayer (shortenedCapacity c q) a).card) =
      ((∑ i, c i) - a) * (boundedMonomialLayer c a).card := by
  calc
    _ = ∑ q ∈ properChainProjections c,
        ((boundedMonomialLayer c a).filter (fun e => e q.1 ≤ q.2)).card := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [shortenedLayer_eq_filter c a q hq]
    _ = _ :=
      projectionLayerDoubleCount c a _ (fun e he => ((memBoundedMonomialLayer c e a).1 he).1)
        (fun e he => ((memBoundedMonomialLayer c e a).1 he).2)

/-- The coordinate-basis argument for (173): once a maximal component gives
`dim` independent coordinates, each projected image must account for all
the selected coordinates that survive. The geometric hypothesis is explicit
and concerns each image, not a sum of fiber dimensions. -/
public theorem shortenedImageDimensionLowerBound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℕ) (a dim : ℕ) (selected : Finset (ι → ℕ))
    (hs : selected ⊆ boundedMonomialLayer c a) (hDim : selected.card = dim)
    (dimImage : (Σ _ : ι, ℕ) → ℕ)
    (hIndependent : ∀ q ∈ properChainProjections c,
      (selected ∩ boundedMonomialLayer (shortenedCapacity c q) a).card ≤ dimImage q) :
    ((∑ i, c i) - a) * dim ≤ ∑ q ∈ properChainProjections c, dimImage q := by
  rw [← hDim]
  apply weightedProjectionLowerBound c a selected dimImage
  · exact fun e he => ((memBoundedMonomialLayer c e a).mp (hs he)).1
  · exact fun e he => ((memBoundedMonomialLayer c e a).mp (hs he)).2
  · intro q hq
    have heq : selected.filter (fun e => e q.1 ≤ q.2) =
        selected ∩ boundedMonomialLayer (shortenedCapacity c q) a := by
      rw [shortenedLayer_eq_filter c a q hq]
      ext e
      simp only [Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun h => ⟨h.1, hs h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    exact heq.symm ▸ hIndependent q hq

/-- The exact cross-multiplied form of the dimension step in §214. The
geometric input is the weighted lower bound from choosing independent
coordinates on a maximal component. No bound for a boundary stratum or
rank-comparison theorem is assumed implicitly. -/
public theorem shortenedLayerDimensionStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℕ) (a dim numerator denominator : ℕ) (ha : a < ∑ i, c i)
    (dimImage : (Σ _ : ι, ℕ) → ℕ)
    (hProjection : ((∑ i, c i) - a) * dim ≤ ∑ q ∈ properChainProjections c, dimImage q)
    (hImage : ∀ q ∈ properChainProjections c,
      denominator * dimImage q ≤
        numerator * (boundedMonomialLayer (shortenedCapacity c q) a).card) :
    denominator * dim ≤ numerator * (boundedMonomialLayer c a).card := by
  have hWeight : 0 < (∑ i, c i) - a := Nat.sub_pos_of_lt ha
  apply Nat.le_of_mul_le_mul_left _ hWeight
  calc
    _ = denominator * (((∑ i, c i) - a) * dim) := by ac_rfl
    _ ≤ denominator * (∑ q ∈ properChainProjections c, dimImage q) :=
      Nat.mul_le_mul_left _ hProjection
    _ = ∑ q ∈ properChainProjections c, denominator * dimImage q := Finset.mul_sum ..
    _ ≤ ∑ q ∈ properChainProjections c,
        numerator * (boundedMonomialLayer (shortenedCapacity c q) a).card :=
      Finset.sum_le_sum hImage
    _ = numerator * (∑ q ∈ properChainProjections c,
        (boundedMonomialLayer (shortenedCapacity c q) a).card) := (Finset.mul_sum ..).symm
    _ = ((∑ i, c i) - a) * (numerator * (boundedMonomialLayer c a).card) := by
      rw [shortenedLayerCardSum]
      ac_rfl

/-- The capacity sum really decreases by the number of removed steps,
including the deletion of an entire two-step chain. -/
public theorem shortenedCapacity_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℕ) (q : Σ _ : ι, ℕ) (hq : q ∈ properChainProjections c) :
    (∑ i, shortenedCapacity c q i) = (∑ i, c i) - (c q.1 - q.2) := by
  have ht : q.2 < c q.1 := by
    simpa only [properChainProjections, Finset.mem_sigma, Finset.mem_univ, Finset.mem_range,
      true_and] using hq
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ q.1),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ q.1)]
  have hEq : (∑ i ∈ Finset.univ.erase q.1, shortenedCapacity c q i) =
      ∑ i ∈ Finset.univ.erase q.1, c i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [shortenedCapacity, ite_eq_right (Finset.ne_of_mem_erase hi)]
  rw [hEq]
  simp [shortenedCapacity]
  omega

/-- Starting with the two boundary socle degrees suffices for every capacity
box of side lengths at most two. `projection` is the missing mathematical
input: it must relate actual dimensions in the same normalized rank stratum
on all shortened quotients. This induction does not prove that input. -/
public theorem shortenedLayerTwoBoundaryInduction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a base numerator denominator : ℕ) (ha : a < base) (dim : (ι → ℕ) → ℕ)
    (boundary : ∀ c : ι → ℕ, (∀ i, c i ≤ 2) → (∑ i, c i) = base ∨ (∑ i, c i) = base+1 →
      denominator * dim c ≤ numerator * (boundedMonomialLayer c a).card)
    (projection : ∀ c : ι → ℕ, (∀ i, c i ≤ 2) → base+2 ≤ (∑ i, c i) →
      ((∑ i, c i) - a) * dim c ≤
        ∑ q ∈ properChainProjections c, dim (shortenedCapacity c q))
    (c : ι → ℕ) (hc : ∀ i, c i ≤ 2) (hbase : base ≤ (∑ i, c i)) :
    denominator * dim c ≤ numerator * (boundedMonomialLayer c a).card := by
  generalize hs : (∑ i, c i) = N at hbase ⊢
  induction N using Nat.strong_induction_on generalizing c with
  | ind N ih =>
    by_cases hsmall : N < base+2
    · exact boundary c hc (by omega)
    · have hlarge : base+2 ≤ (∑ i, c i) := by omega
      apply shortenedLayerDimensionStep c a _ numerator denominator (by omega)
        (fun q => dim (shortenedCapacity c q)) (projection c hc hlarge)
      intro q hq
      have ht : q.2 < c q.1 := by
        simpa only [properChainProjections, Finset.mem_sigma, Finset.mem_univ, Finset.mem_range,
          true_and] using hq
      have hcap : ∀ i, shortenedCapacity c q i ≤ 2 := by
        intro i
        by_cases hi : i = q.1
        · simp only [shortenedCapacity, ite_eq_left hi]
          exact (Nat.le_of_lt ht).trans (hc q.1)
        · simpa only [shortenedCapacity, ite_eq_right hi] using hc i
      have hshort := shortenedCapacity_sum c q hq
      have hmax := hc q.1
      exact ih (∑ i, shortenedCapacity c q i) (by omega) _ hcap rfl (by omega)

#print axioms shortenedImageDimensionLowerBound
#print axioms shortenedLayerDimensionStep
#print axioms shortenedCapacity_sum
#print axioms shortenedLayerTwoBoundaryInduction

end PublicationFormalization.H1053
