module

public import PublicationFormalization.H1053.F06BaseHilbert
public import PublicationFormalization.H1053.LateProduct
import Mathlib.LinearAlgebra.Dimension.RankNullity

open scoped BigOperators

namespace PublicationFormalization.H1053

/-- Number of potential columns in an ordinary degree, one contribution
per generator index, including repetitions of the same degree. -/
@[expose] public def lateRankLoad {ι : Type*} (s : Finset ι)
    (H : Nat → Nat) (N : Nat) (b : ι → Nat) (T : Nat) : Nat :=
  ∑ i ∈ s, if N - b i ≤ T then H (T - (N - b i)) else 0

private theorem lateProductCoefficientInt {ι : Type*} (s : Finset ι)
    (H : Nat → Nat) (P : Polynomial Int) (b : ι → Nat) {N B j : Nat}
    (hsocle : 2 * B < N) (hdegrees : ∀ i ∈ s, b i ≤ B) (hj : j ≤ N)
    (hP : ∀ j, P.coeff j = (H j : Int)) :
    (P * ∏ i ∈ s, (1 - Polynomial.X ^ (N - b i))).coeff j =
      (H j : Int) - (lateRankLoad s H N b j : Int) := by
  rw [lateProductCoefficient s b P hsocle hdegrees hj, hP]
  congr 1
  rw [lateRankLoad, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp [*]

/-- The product used by the formal rank assembly and the linear sum in
§736 have equal positive truncations in every degree. They need not be
equal as polynomials beyond the socle. -/
public theorem f06PositiveTruncation_product_eq_sum {ι : Type*} (s : Finset ι)
    (H : Nat → Nat) (P : Polynomial Int) (b : ι → Nat) {N B : Nat}
    (hsocle : 2 * B < N) (hdegrees : ∀ i ∈ s, b i ≤ B)
    (hP : ∀ j, P.coeff j = (H j : Int)) (hN : H N = 1)
    (hpositive : ∀ j ≤ N, 0 < H j) (T : Nat) :
    let Q := P * ∏ i ∈ s, (1 - Polynomial.X ^ (N - b i))
    let L := P * (1 - ∑ i ∈ s, Polynomial.X ^ (N - b i))
    (if ∀ j : Fin (T + 1), 0 < Q.coeff j then (Q.coeff T).toNat else 0) =
      (if ∀ j : Fin (T + 1), 0 < L.coeff j then (L.coeff T).toNat else 0) := by
  classical
  let Q := P * ∏ i ∈ s, (1 - Polynomial.X ^ (N - b i))
  let L := P * (1 - ∑ i ∈ s, Polynomial.X ^ (N - b i))
  change (if ∀ j : Fin (T + 1), 0 < Q.coeff j then (Q.coeff T).toNat else 0) =
    (if ∀ j : Fin (T + 1), 0 < L.coeff j then (L.coeff T).toNat else 0)
  have heq (j : Nat) (hj : j ≤ N) : Q.coeff j = L.coeff j := by
    dsimp only [Q, L]
    rw [lateProductCoefficient s b P hsocle hdegrees hj, mul_sub, mul_one,
      Finset.mul_sum, Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_mul_X_pow']
  by_cases hTN : T ≤ N
  · have htest : (∀ j : Fin (T + 1), 0 < Q.coeff j) ↔ (∀ j : Fin (T + 1), 0 < L.coeff j) := by
      constructor <;> intro h j <;>
        simpa only [heq j ((Nat.le_of_lt_succ j.isLt).trans hTN)] using h j
    exact if_congr htest (congrArg Int.toNat (heq T hTN)) rfl
  · by_cases hs : s.Nonempty
    · obtain ⟨i, hi⟩ := hs
      have hv : 0 < H (N - (N - b i)) := hpositive _ (Nat.sub_le _ _)
      have hload : 1 ≤ lateRankLoad s H N b N := by
        apply hv.trans_le
        simpa only [lateRankLoad, ite_eq_left (Nat.sub_le N (b i))] using
          (Finset.single_le_sum (f := fun j => if N - b j ≤ N then H (N - (N - b j)) else 0)
            (fun j _ => Nat.zero_le _) hi)
      have hq : Q.coeff N ≤ 0 := by
        dsimp only [Q]
        rw [lateProductCoefficientInt s H P b hsocle hdegrees le_rfl hP, hN]
        omega
      have hl : L.coeff N ≤ 0 := (heq N le_rfl) ▸ hq
      let k : Fin (T + 1) := ⟨N, by omega⟩
      rw [ite_eq_right (fun h => (not_lt_of_ge hq) (h k)),
        ite_eq_right (fun h => (not_lt_of_ge hl) (h k))]
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      simp [Q, L, he]

/-- Specialization of the truncation identity to the actual Hilbert
polynomial of a monomial complete intersection. -/
public theorem f06Baseline_positiveTruncation_product_eq_sum {ι : Type*} [Fintype ι]
    (caps : List Nat) (b : ι → Nat) {B : Nat} (hsocle : 2 * B < caps.sum)
    (hdegrees : ∀ i, b i ≤ B) (T : Nat) :
    let Q := f06BaselinePolynomial caps * ∏ i : ι, (1 - Polynomial.X ^ (caps.sum - b i))
    let L := f06BaselinePolynomial caps * (1 - ∑ i : ι, Polynomial.X ^ (caps.sum - b i))
    (if ∀ j : Fin (T + 1), 0 < Q.coeff j then (Q.coeff T).toNat else 0) =
      (if ∀ j : Fin (T + 1), 0 < L.coeff j then (L.coeff T).toNat else 0) :=
  f06PositiveTruncation_product_eq_sum Finset.univ (f06PowerCount caps) _ b hsocle
    (fun i _ => hdegrees i) (f06BaselinePolynomial_coeff caps)
    (f06BaselineCount_socle caps) (f06BaselineCount_positive caps) T

/-- Exact coefficient interface to §736. The polynomial `P` represents the
baseline Hilbert series, and `hlayers` is the remaining rank obligation in
all degrees through the first nonpositive raw coefficient. -/
public theorem f06HilbertMatchesPositiveProduct {n : Nat} {K ι : Type*} [Field K]
    (cap : F06Exponent n) (g : ι → MvPolynomial (Fin n) K)
    (s : Finset ι) (H : Nat → Nat) (P : Polynomial Int) (b : ι → Nat)
    {N B T : Nat} (hsocle : 2 * B < N) (hdegrees : ∀ i ∈ s, b i ≤ B) (hT : T ≤ N)
    (hP : ∀ j, P.coeff j = (H j : Int))
    (hlayers : ∀ j ≤ N, (∀ i < j, lateRankLoad s H N b i < H i) →
      Module.finrank K
        (MvPolynomial.homogeneousSubmodule (Fin n) K j ⧸ f06IdealDegreeRelations cap j g) =
      H j - lateRankLoad s H N b j) :
    let Q := P * ∏ i ∈ s, (1 - Polynomial.X ^ (N - b i))
    Module.finrank K
      (MvPolynomial.homogeneousSubmodule (Fin n) K T ⧸ f06IdealDegreeRelations cap T g) =
      if ∀ j : Fin (T + 1), 0 < Q.coeff j then (Q.coeff T).toNat else 0 := by
  let Q := P * ∏ i ∈ s, (1 - Polynomial.X ^ (N - b i))
  change _ = if ∀ j : Fin (T + 1), 0 < Q.coeff j then (Q.coeff T).toNat else 0
  have hcoeff (j : Nat) (hj : j ≤ N) :
      Q.coeff j = (H j : Int) - (lateRankLoad s H N b j : Int) :=
    lateProductCoefficientInt s H P b hsocle hdegrees hj hP
  have hpred : (∀ j : Fin (T + 1), 0 < Q.coeff j) ↔
      (∀ j : Fin (T + 1), lateRankLoad s H N b j < H j) := by
    have h (j : Fin (T + 1)) : (j : Nat) ≤ N := (Nat.le_of_lt_succ j.isLt).trans hT
    constructor <;> intro hp j
    · have hh := hp j
      rw [hcoeff j (h j)] at hh
      omega
    · rw [hcoeff j (h j)]
      have hh := hp j
      omega
  rw [f06HilbertPositiveTruncation cap g H (lateRankLoad s H N b) T
    (fun j h => hlayers j (h.trans hT))]
  have htoNat : ((H T : Int) - (lateRankLoad s H N b T : Int)).toNat =
      H T - lateRankLoad s H N b T := by omega
  by_cases hp : ∀ j : Fin (T + 1), 0 < Q.coeff j
  · rw [ite_eq_left (hpred.mp hp), ite_eq_left hp, hcoeff T hT, htoNat]
  · rw [ite_eq_right (fun h => hp (hpred.mpr h)), ite_eq_right hp]

/-- Coefficientwise identity in all degrees, not just through the socle.
The only remaining inputs are the baseline Hilbert coefficients and the rank
calculation up to the first zero. For a nonempty list the raw coefficient
at the socle is already nonpositive; for an empty list it is zero in degree
`N+1`. Thus later coefficients of the product cannot revive the quotient. -/
public theorem f06HilbertSeriesFromLayerRanks {n : Nat} {K ι : Type*} [Field K]
    (cap : F06Exponent n) (g : ι → MvPolynomial (Fin n) K)
    (s : Finset ι) (H : Nat → Nat) (P : Polynomial Int) (b : ι → Nat)
    {N B : Nat} (hsocle : 2 * B < N) (hdegrees : ∀ i ∈ s, b i ≤ B)
    (hcap : f06Weight cap = N) (hg : ∀ j, (g j).IsHomogeneous (N - b j))
    (hP : ∀ j, P.coeff j = (H j : Int)) (hN : H N = 1)
    (hpositive : ∀ j ≤ N, 0 < H j) (hnext : H (N + 1) = 0)
    (hlayers : ∀ j ≤ N, (∀ i < j, lateRankLoad s H N b i < H i) →
      Module.finrank K
        (MvPolynomial.homogeneousSubmodule (Fin n) K j ⧸ f06IdealDegreeRelations cap j g) =
      H j - lateRankLoad s H N b j) (T : Nat) :
    let Q := P * ∏ i ∈ s, (1 - Polynomial.X ^ (N - b i))
    Module.finrank K
      (MvPolynomial.homogeneousSubmodule (Fin n) K T ⧸ f06IdealDegreeRelations cap T g) =
      if ∀ j : Fin (T + 1), 0 < Q.coeff j then (Q.coeff T).toNat else 0 := by
  classical
  by_cases hTN : T ≤ N
  · exact f06HilbertMatchesPositiveProduct cap g s H P b hsocle hdegrees hTN hP hlayers
  let Q := P * ∏ i ∈ s, (1 - Polynomial.X ^ (N - b i))
  change _ = if ∀ j : Fin (T + 1), 0 < Q.coeff j then (Q.coeff T).toNat else 0
  have hstop : ∃ j ≤ N + 1, Q.coeff j ≤ 0 := by
    by_cases hs : s.Nonempty
    · obtain ⟨i, hi⟩ := hs
      have hv : 0 < H (N - (N - b i)) := hpositive _ (Nat.sub_le _ _)
      have hNle : 1 ≤ lateRankLoad s H N b N := by
        apply hv.trans_le
        simpa only [lateRankLoad, ite_eq_left (Nat.sub_le N (b i))] using
          (Finset.single_le_sum (f := fun j => if N - b j ≤ N then H (N - (N - b j)) else 0)
            (fun j _ => Nat.zero_le _) hi)
      refine ⟨N, Nat.le_succ N, ?_⟩
      change (P * ∏ i ∈ s, (1 - Polynomial.X ^ (N - b i))).coeff N ≤ 0
      rw [lateProductCoefficientInt s H P b hsocle hdegrees le_rfl hP, hN]
      omega
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      refine ⟨N + 1, le_rfl, ?_⟩
      simp [Q, he, hP, hnext]
  obtain ⟨j, hj, hz⟩ := hstop
  have hlo : ¬ (∀ j : Fin (T + 1), 0 < Q.coeff j) := by
    intro h
    exact (not_lt_of_ge hz) (h ⟨j, by omega⟩)
  rw [ite_eq_right hlo]
  exact f06HilbertZeroPastSocle cap g (fun j => N - b j) hg (by omega)

/-- §736 for an actual finite homogeneous generator family, conditional
only on maximal ranks through the first zero. The ambient dimensions,
baseline polynomial and end cutoff are proved from the cap list. -/
public theorem f06HilbertSeriesMonomialFromMaximalRanks {K ι : Type*} [Field K] [Fintype ι]
    (caps : List Nat) (g : ι → MvPolynomial (Fin caps.length) K) (b : ι → Nat)
    {B : Nat} (hsocle : 2 * B < caps.sum) (hdegrees : ∀ i, b i ≤ B)
    (hg : ∀ i, (g i).IsHomogeneous (caps.sum - b i))
    (hRanks : ∀ t ≤ caps.sum,
      (∀ j < t, lateRankLoad Finset.univ (f06PowerCount caps) caps.sum b j < f06PowerCount caps j) →
      Module.finrank K (f06LayerRelations (exponentOfList caps.length caps) t g
        (fun i => caps.sum - b i)) =
        min (f06PowerCount caps t) (lateRankLoad Finset.univ (f06PowerCount caps) caps.sum b t))
    (T : Nat) :
    let Q := f06BaselinePolynomial caps * ∏ i : ι, (1 - Polynomial.X ^ (caps.sum - b i))
    Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin caps.length) K T ⧸
      f06IdealDegreeRelations (exponentOfList caps.length caps) T g) =
      if ∀ j : Fin (T + 1), 0 < Q.coeff j then (Q.coeff T).toNat else 0 := by
  apply f06HilbertSeriesFromLayerRanks _ g Finset.univ (f06PowerCount caps)
    (f06BaselinePolynomial caps) b hsocle (fun i _ => hdegrees i) (f06Weight_capsList caps) hg
    (f06BaselinePolynomial_coeff caps) (f06BaselineCount_socle caps) (f06BaselineCount_positive caps)
    (f06BaselineCount_zero_above caps _ (Nat.lt_succ_self _))
  intro t ht hBefore
  let cap := exponentOfList caps.length caps
  rw [(f06IdealDegreeEquiv cap t g (fun i => caps.sum - b i) hg).finrank_eq, Submodule.finrank_quotient,
    hRanks t ht hBefore, Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
    nsmul_eq_mul, mul_one, Finset.card_univ, f06BaselineLayer_card]
  exact tsub_min

/-- The exact written formula of §736 for any family for which the
remaining rank hypotheses have been verified. -/
public theorem f06HilbertSeriesMonomialFromMaximalRanks_sum {K ι : Type*} [Field K] [Fintype ι]
    (caps : List Nat) (g : ι → MvPolynomial (Fin caps.length) K) (b : ι → Nat)
    {B : Nat} (hsocle : 2 * B < caps.sum) (hdegrees : ∀ i, b i ≤ B)
    (hg : ∀ i, (g i).IsHomogeneous (caps.sum - b i))
    (hRanks : ∀ t ≤ caps.sum,
      (∀ j < t, lateRankLoad Finset.univ (f06PowerCount caps) caps.sum b j < f06PowerCount caps j) →
      Module.finrank K (f06LayerRelations (exponentOfList caps.length caps) t g
        (fun i => caps.sum - b i)) =
        min (f06PowerCount caps t) (lateRankLoad Finset.univ (f06PowerCount caps) caps.sum b t))
    (T : Nat) :
    let L := f06BaselinePolynomial caps * (1 - ∑ i : ι, Polynomial.X ^ (caps.sum - b i))
    Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin caps.length) K T ⧸
      f06IdealDegreeRelations (exponentOfList caps.length caps) T g) =
      if ∀ j : Fin (T + 1), 0 < L.coeff j then (L.coeff T).toNat else 0 :=
  (f06HilbertSeriesMonomialFromMaximalRanks caps g b hsocle hdegrees hg hRanks T).trans
    (f06Baseline_positiveTruncation_product_eq_sum caps b hsocle hdegrees T)

end PublicationFormalization.H1053
