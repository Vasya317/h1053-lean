module

public import PublicationFormalization.H1053.GenericRanks
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open scoped BigOperators

namespace PublicationFormalization.H1053

variable {K σ : Type*} [Field K]

/-- A numerical witness certifies persistence of a rank *lower bound*,
even when that rank is smaller than both ambient matrix dimensions. -/
public theorem rankLowerPolynomial {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (A : Matrix ρ κ (MvPolynomial σ K)) (x : σ → K) :
    ∃ p : MvPolynomial σ K, MvPolynomial.eval x p ≠ 0 ∧
      ∀ y : σ → K, MvPolynomial.eval y p ≠ 0 →
        (A.map (MvPolynomial.eval x)).rank ≤ (A.map (MvPolynomial.eval y)).rank := by
  classical
  let Ax := A.map (MvPolynomial.eval x)
  let f := Ax.mulVecLin
  let U := f.range
  let r := Module.finrank K U
  let E : U ≃ₗ[K] (Fin r → K) := LinearEquiv.ofFinrankEq U _ (by
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin])
  obtain ⟨P,hP⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  let Q : Matrix (Fin r) ρ K := (E.toLinearMap.comp P).toMatrix'
  let D : Matrix (Fin r) κ (MvPolynomial σ K) := Q.map MvPolynomial.C * A
  have mapD (y : σ → K) : D.map (MvPolynomial.eval y) = Q*(A.map (MvPolynomial.eval y)) := by
    have hconst : (Q.map MvPolynomial.C).map (MvPolynomial.eval y) = Q := by
      ext i j
      simp
    dsimp only [D]
    rw [Matrix.map_mul,hconst]
  have hsurj : Function.Surjective (Q*Ax).mulVec := by
    change Function.Surjective ((Q*Ax).mulVecLin)
    rw [← Matrix.toLin'_apply',Matrix.toLin'_mul]
    dsimp only [Q]
    rw [Matrix.toLin'_toMatrix',Matrix.toLin'_apply']
    intro v
    obtain ⟨z,hz⟩ := (LinearMap.range_eq_top.mp f.range_rangeRestrict) (E.symm v)
    refine ⟨z,?_⟩
    change E (P (f z)) = v
    have hsame : U.subtype (E.symm v) = f z := congrArg U.subtype hz.symm
    rw [← hsame,show P (U.subtype (E.symm v)) = E.symm v from DFunLike.congr_fun hP _]
    exact E.apply_symm_apply v
  have hx : (D.map (MvPolynomial.eval x)).rank = Fintype.card (Fin r) := by
    rw [mapD]
    exact Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj
  have hrc : Fintype.card (Fin r) ≤ Fintype.card κ := hx.symm.trans_le (Matrix.rank_le_card_width _)
  obtain ⟨p,hp,hforce⟩ := maximalRankPolynomial D x (by rwa [min_eq_left hrc])
  refine ⟨p,hp,fun y hy => ?_⟩
  have hb := hforce y hy
  rw [min_eq_left hrc,mapD,Fintype.card_fin] at hb
  change r ≤ (A.map (MvPolynomial.eval y)).rank
  rw [← hb]
  exact Matrix.rank_mul_le_right _ _

/-- At finitely many layers, retain every rank achieved at one exact
specialization on a single open set containing that specialization. -/
public theorem commonRankLowerPolynomial {ι : Type*} (layers : Finset ι)
    {ρ κ : ι → Type*} [∀ i, Fintype (ρ i)] [∀ i, Fintype (κ i)]
    (A : (i : ι) → Matrix (ρ i) (κ i) (MvPolynomial σ K)) (x : σ → K) :
    ∃ p : MvPolynomial σ K, MvPolynomial.eval x p ≠ 0 ∧
      ∀ y : σ → K, MvPolynomial.eval y p ≠ 0 → ∀ i ∈ layers,
        ((A i).map (MvPolynomial.eval x)).rank ≤ ((A i).map (MvPolynomial.eval y)).rank := by
  choose witnesses hnon hbound using fun i => rankLowerPolynomial (A i) x
  refine ⟨∏ i ∈ layers, witnesses i, (evalProductNeZeroIff layers witnesses x).mpr (fun i _ => hnon i), ?_⟩
  intro y hy i hi
  exact hbound i y ((evalProductNeZeroIff layers witnesses y).mp hy i hi)

/-- For span presentations, generic quotient dimensions are at most
those at the monomial specialization in every certified layer. This
does not assert the reverse inequality or a regular sequence. -/
public theorem commonQuotientDimensionUpper {ι : Type*} (layers : Finset ι)
    {ρ κ : ι → Type*} [∀ i, Fintype (ρ i)] [∀ i, Fintype (κ i)]
    (A : (i : ι) → Matrix (ρ i) (κ i) (MvPolynomial σ K)) (x : σ → K) :
    ∃ p : MvPolynomial σ K, MvPolynomial.eval x p ≠ 0 ∧
      ∀ y : σ → K, MvPolynomial.eval y p ≠ 0 → ∀ i ∈ layers,
        Fintype.card (ρ i) - ((A i).map (MvPolynomial.eval y)).rank ≤
          Fintype.card (ρ i) - ((A i).map (MvPolynomial.eval x)).rank := by
  obtain ⟨p,hp,h⟩ := commonRankLowerPolynomial layers A x
  exact ⟨p,hp,fun y hy i hi => Nat.sub_le_sub_left (h y hy i hi) _⟩

end PublicationFormalization.H1053
