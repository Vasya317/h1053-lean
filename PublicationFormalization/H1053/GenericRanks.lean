module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace PublicationFormalization.H1053

open scoped BigOperators

variable {K σ ι : Type*} [Field K]

/-- The nonvanishing conditions for all prescribed layers are combined into
the nonvanishing condition for one polynomial in the shared coefficients. -/
public theorem evalProductNeZeroIff (layers : Finset ι)
    (p : ι → MvPolynomial σ K) (point : σ → K) :
    MvPolynomial.eval point (∏ i ∈ layers, p i) ≠ 0 ↔
      ∀ i ∈ layers, MvPolynomial.eval point (p i) ≠ 0 := by
  rw [map_prod, Finset.prod_ne_zero_iff]

/-- Individual witnesses need not use the same point. Nonzero product plus
evaluation extensionality over an infinite field gives one common point. -/
public theorem existsCommonNonvanishing [Infinite K] (layers : Finset ι)
    (p : ι → MvPolynomial σ K)
    (witness : ∀ i ∈ layers, ∃ point : σ → K, MvPolynomial.eval point (p i) ≠ 0) :
    ∃ point : σ → K, ∀ i ∈ layers, MvPolynomial.eval point (p i) ≠ 0 := by
  have hp : ∀ i ∈ layers, p i ≠ 0 := by
    intro i hi hzero
    obtain ⟨point, hpoint⟩ := witness i hi
    exact hpoint (by rw [hzero, map_zero])
  have hprod : ∏ i ∈ layers, p i ≠ 0 := Finset.prod_ne_zero_iff.mpr hp
  by_contra! h
  apply hprod
  apply MvPolynomial.funext
  intro point
  rw [map_zero]
  by_contra hpoint
  obtain ⟨i, hi, hz⟩ := h point
  exact (evalProductNeZeroIff layers p point).mp hpoint i hi hz

/-- The matrix shapes may vary between layers. A nonzero selected
maximal-size minor at each (possibly different) witness point gives a common
choice of coefficients with maximal rank in every layer. This theorem does
not supply a witness or identify any concrete manuscript matrix. -/
public theorem existsCommonMaximalRank [Infinite K] (layers : Finset ι)
    (m n : ι → Nat)
    (A : (i : ι) → Matrix (Fin (m i)) (Fin (n i)) (MvPolynomial σ K))
    (rows : (i : ι) → Fin (min (m i) (n i)) → Fin (m i))
    (cols : (i : ι) → Fin (min (m i) (n i)) → Fin (n i))
    (witness : ∀ i ∈ layers, ∃ point : σ → K,
      (((A i).map (MvPolynomial.eval point)).submatrix (rows i) (cols i)).det ≠ 0) :
    ∃ point : σ → K, ∀ i ∈ layers,
      ((A i).map (MvPolynomial.eval point)).rank = min (m i) (n i) := by
  let p (i : ι) := ((A i).submatrix (rows i) (cols i)).det
  have h (i : ι) (point : σ → K) :
      MvPolynomial.eval point (p i) =
        (((A i).map (MvPolynomial.eval point)).submatrix (rows i) (cols i)).det :=
    (MvPolynomial.eval point).map_det_submatrix (A i) (rows i) (cols i)
  obtain ⟨point, hpoint⟩ := existsCommonNonvanishing layers p (by
    intro i hi
    obtain ⟨x, hx⟩ := witness i hi
    exact ⟨x, by rwa [h]⟩)
  refine ⟨point, fun i hi => ?_⟩
  have hdet := hpoint i hi
  rw [h] at hdet
  have hlow := Matrix.rank_submatrix_le ((A i).map (MvPolynomial.eval point)) (rows i) (cols i)
  rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hlow
  refine le_antisymm (le_min ?_ ?_) hlow
  · simpa using Matrix.rank_le_card_height ((A i).map (MvPolynomial.eval point))
  · simpa using Matrix.rank_le_card_width ((A i).map (MvPolynomial.eval point))

/-- A full-row-rank witness admits a numerical right inverse. Freeze that
inverse and use the determinant of the resulting square product as the
polynomial witness; no search through minors is required. -/
private theorem fullRowRankPolynomial {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (A : Matrix ρ κ (MvPolynomial σ K)) (x : σ → K)
    (hx : (A.map (MvPolynomial.eval x)).rank = Fintype.card ρ) :
    ∃ p : MvPolynomial σ K, MvPolynomial.eval x p ≠ 0 ∧
      ∀ y : σ → K, MvPolynomial.eval y p ≠ 0 →
        (A.map (MvPolynomial.eval y)).rank = Fintype.card ρ := by
  classical
  obtain ⟨R, hR⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hx)
  let p := (A * R.map MvPolynomial.C).det
  have hdet (y : σ → K) : MvPolynomial.eval y p =
      ((A.map (MvPolynomial.eval y)) * R).det := by
    have hconst : (R.map MvPolynomial.C).map (MvPolynomial.eval y) = R := by
      ext i j
      simp
    unfold p
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, hconst]
  refine ⟨p, by rw [hdet, hR, Matrix.det_one]; exact one_ne_zero, ?_⟩
  intro y hy
  rw [hdet] at hy
  have h := Matrix.rank_mul_le_left (A.map (MvPolynomial.eval y)) R
  rw [Matrix.rank_of_det_ne_zero hy] at h
  exact le_antisymm (Matrix.rank_le_card_height _) h

/-- A maximal-rank numerical specialization of a rectangular polynomial
matrix yields a nonvanishing condition that forces every subsequent
specialization on this set to have maximal rank. -/
public theorem maximalRankPolynomial {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (A : Matrix ρ κ (MvPolynomial σ K)) (x : σ → K)
    (hx : (A.map (MvPolynomial.eval x)).rank = min (Fintype.card ρ) (Fintype.card κ)) :
    ∃ p : MvPolynomial σ K, MvPolynomial.eval x p ≠ 0 ∧
      ∀ y : σ → K, MvPolynomial.eval y p ≠ 0 →
        (A.map (MvPolynomial.eval y)).rank = min (Fintype.card ρ) (Fintype.card κ) := by
  rcases le_total (Fintype.card ρ) (Fintype.card κ) with h | h
  · rw [min_eq_left h] at hx ⊢
    exact fullRowRankPolynomial A x hx
  · rw [min_eq_right h] at hx ⊢
    have ht : (A.transpose.map (MvPolynomial.eval x)).rank = Fintype.card κ := by
      rw [Matrix.transpose_map, Matrix.rank_transpose]
      exact hx
    obtain ⟨p, hp, hforce⟩ := fullRowRankPolynomial A.transpose x ht
    refine ⟨p, hp, fun y hy => ?_⟩
    have hy' := hforce y hy
    rwa [Matrix.transpose_map, Matrix.rank_transpose] at hy'

end PublicationFormalization.H1053
