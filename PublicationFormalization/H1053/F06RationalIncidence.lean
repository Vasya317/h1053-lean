module

public import PublicationFormalization.H1053.GenericRanks
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.Away.Basic

open scoped BigOperators

namespace PublicationFormalization.H1053

variable {K : Type*} [Field K]

private theorem away_isAlgebraic {P : Type*} [CommRing P] [IsDomain P]
    (d : P) (hd : d ≠ 0) : Algebra.IsAlgebraic P (Localization.Away d) := by
  constructor
  intro z
  obtain ⟨e, num, he⟩ := IsLocalization.Away.surj d z
  refine ⟨Polynomial.C (d ^ e) * Polynomial.X - Polynomial.C num, ?_, ?_⟩
  · intro h
    have hc := congrArg (fun p : Polynomial P => p.coeff 1) h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
      Polynomial.coeff_C_of_ne_zero (by decide : 1 ≠ 0), sub_zero, Polynomial.coeff_zero] at hc
    exact (pow_ne_zero _ hd) hc
  · rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C,
      map_pow, mul_comm, he, sub_self]

/-- Localizing at the common denominator does not add transcendence
parameters. In particular rational charts have the same dimension bound
as their polynomial parameter space. -/
private theorem trdeg_away_mvPolynomial {m : Nat} (d : MvPolynomial (Fin m) K) (hd : d ≠ 0) :
    Algebra.trdeg K (Localization.Away d) = (m : Cardinal) := by
  let P := MvPolynomial (Fin m) K
  let L := Localization.Away d
  let _ : IsDomain L := Localization.Away.isDomain hd
  let _ : FaithfulSMul P L := (faithfulSMul_iff_algebraMap_injective P L).mpr
    (IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors hd))
  let _ : Algebra.IsAlgebraic P L := away_isAlgebraic d hd
  change Algebra.trdeg K L = _
  rw [← trdeg_add_eq K P (A := L), trdeg_eq_zero (R := P) (A := L), add_zero]
  change Algebra.trdeg K (MvPolynomial (Fin m) K) = _
  simp [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype]

/-- If a chart into n coefficients is given by rational functions of m<n
parameters and one common nonzero denominator, its regular image lies in
the zero set of a nonzero polynomial. No assertion is made at poles. -/
public theorem f06RationalChartVanishing (m n : Nat) (hmn : m < n)
    (den : MvPolynomial (Fin m) K) (hden : den ≠ 0)
    (num : Fin n → MvPolynomial (Fin m) K) :
    ∃ P : MvPolynomial (Fin n) K, P ≠ 0 ∧
      ∀ x : Fin m → K, MvPolynomial.eval x den ≠ 0 →
        MvPolynomial.eval (fun i => MvPolynomial.eval x (num i) / MvPolynomial.eval x den) P = 0 := by
  classical
  let R := MvPolynomial (Fin m) K
  let L := Localization.Away den
  let z (i : Fin n) : L := algebraMap R L (num i) * IsLocalization.Away.invSelf den
  have hnot : ¬ AlgebraicIndependent K z := by
    intro hin
    have hc := hin.lift_cardinalMk_le_trdeg
    rw [trdeg_away_mvPolynomial den hden] at hc
    have hmn' : n ≤ m := by simpa [Cardinal.mk_fintype] using hc
    exact (Nat.not_le_of_lt hmn) hmn'
  have hex : ∃ P : MvPolynomial (Fin n) K, MvPolynomial.aeval z P = 0 ∧ P ≠ 0 := by
    by_contra h
    apply hnot
    rw [algebraicIndependent_iff]
    intro p hp
    by_contra hn
    exact h ⟨p, hp, hn⟩
  obtain ⟨P, hzero, hP⟩ := hex
  refine ⟨P, hP, fun x hx => ?_⟩
  let φ : L →ₐ[K] K := IsLocalization.Away.liftAlgHom den
    (f := MvPolynomial.aeval x) (isUnit_iff_ne_zero.mpr hx)
  have hmap (a : R) : φ (algebraMap R L a) = MvPolynomial.eval x a :=
    IsLocalization.Away.lift_eq den (g := MvPolynomial.eval x) (isUnit_iff_ne_zero.mpr hx) a
  have hinv : MvPolynomial.eval x den * φ (IsLocalization.Away.invSelf (S := L) den) = 1 := by
    have h := congrArg φ (IsLocalization.Away.mul_invSelf (S := L) den)
    rwa [map_mul, map_one, hmap] at h
  have hpoint (i : Fin n) : φ (z i) = MvPolynomial.eval x (num i) / MvPolynomial.eval x den := by
    apply (eq_div_iff hx).mpr
    rw [show φ (z i) = φ (algebraMap R L (num i) * IsLocalization.Away.invSelf den) from rfl,
      map_mul, hmap, mul_assoc, mul_comm (φ (IsLocalization.Away.invSelf (S := L) den)), hinv, mul_one]
  have h := congrArg φ hzero
  rw [map_zero, MvPolynomial.comp_aeval_apply] at h
  simpa only [hpoint, MvPolynomial.aeval_eq_eval] using h

/-- A chart for an exceptional coefficient set, with fewer free
parameters than coefficients and a specified nonzero denominator. -/
public structure F06RationalChart (K : Type*) [Field K] (n : Nat) where
  parameters : Nat
  strict : parameters < n
  denominator : MvPolynomial (Fin parameters) K
  denominator_ne_zero : denominator ≠ 0
  numerator : Fin n → MvPolynomial (Fin parameters) K

@[expose] public def F06RationalChart.regularImage {n : Nat} (chart : F06RationalChart K n) :
    Set (Fin n → K) :=
  {y | ∃ x : Fin chart.parameters → K, MvPolynomial.eval x chart.denominator ≠ 0 ∧
    y = fun i => MvPolynomial.eval x (chart.numerator i) / MvPolynomial.eval x chart.denominator}

/-- Finite unions of smaller rational chart images have a single
nonzero vanishing polynomial. Over an infinite field some coefficient
vector avoids all of them simultaneously. -/
public theorem f06FiniteRationalChartsAvoided {ι : Type*} {n : Nat} [Infinite K]
    (s : Finset ι) (chart : ι → F06RationalChart K n) :
    ∃ P : MvPolynomial (Fin n) K, P ≠ 0 ∧ (∃ y, MvPolynomial.eval y P ≠ 0) ∧
      ∀ y, MvPolynomial.eval y P ≠ 0 → ∀ i ∈ s, y ∉ (chart i).regularImage := by
  classical
  have hlocal (i : ι) : ∃ p : MvPolynomial (Fin n) K, p ≠ 0 ∧
      ∀ y ∈ (chart i).regularImage, MvPolynomial.eval y p = 0 := by
    let c := chart i
    obtain ⟨p, hp, h⟩ := f06RationalChartVanishing c.parameters n c.strict
      c.denominator c.denominator_ne_zero c.numerator
    refine ⟨p, hp, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx
  choose p hp hvanishes using hlocal
  let P := ∏ i ∈ s, p i
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hp i
  refine ⟨P, hP, ?_, ?_⟩
  · by_contra h
    apply hP
    apply MvPolynomial.funext
    intro y
    rw [map_zero]
    by_contra hy
    exact h ⟨y, hy⟩
  · intro y hy i hi hmem
    exact (evalProductNeZeroIff s p y).mp hy i hi (hvanishes i y hmem)

/-- Cramer's rule in the exact rational chart form used after choosing an
invertible pivot block. One determinant serves as the common denominator
for all solved coordinates. The right-hand side may already contain
the symbolic free coordinates. -/
public theorem f06LinearPivotChartCoordinates {σ ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (MvPolynomial σ K)) (b : ι → MvPolynomial σ K)
    (x : σ → K) (y : ι → K) (hdet : MvPolynomial.eval x A.det ≠ 0)
    (hsolve : (A.map (MvPolynomial.eval x)).mulVec y = fun j => MvPolynomial.eval x (b j)) :
    ∀ i, y i = MvPolynomial.eval x (A.adjugate.mulVec b i) / MvPolynomial.eval x A.det := by
  intro i
  let A' := A.map (MvPolynomial.eval x)
  have hden : MvPolynomial.eval x A.det = A'.det := (MvPolynomial.eval x).map_det A
  have hnum : MvPolynomial.eval x (A.adjugate.mulVec b i) =
      A'.adjugate.mulVec (fun j => MvPolynomial.eval x (b j)) i := by
    have ha : A.adjugate.map (MvPolynomial.eval x) = A'.adjugate :=
      (MvPolynomial.eval x).map_adjugate A
    rw [RingHom.map_mulVec, ha]
    rfl
  have hs := congrArg (fun v : ι → K => A'.adjugate.mulVec v i) hsolve
  change A'.adjugate.mulVec (A'.mulVec y) i = _ at hs
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul] at hs
  apply (eq_div_iff hdet).mpr
  rw [hden, hnum, mul_comm, hs]

/-- Selecting coordinates from a linear system solution and its free
parameters gives an actual smaller rational chart. This keeps the common
denominator attached to the same invertible pivot block. -/
public theorem f06LinearPivotGraphChart {m r n : Nat} (hsize : m < n)
    (A : Matrix (Fin r) (Fin r) (MvPolynomial (Fin m) K)) (hne : A.det ≠ 0)
    (b : Fin r → MvPolynomial (Fin m) K) (select : Fin n → Fin r ⊕ Fin m) :
    ∃ chart : F06RationalChart K n,
      ∀ (x : Fin m → K) (y : Fin r → K), MvPolynomial.eval x A.det ≠ 0 →
        (A.map (MvPolynomial.eval x)).mulVec y = (fun i => MvPolynomial.eval x (b i)) →
          (fun i => Sum.elim y x (select i)) ∈ chart.regularImage := by
  let chart : F06RationalChart K n :=
    ⟨m, hsize, A.det, hne, fun i => (select i).elim (A.adjugate.mulVec b)
      (fun j => MvPolynomial.X j * A.det)⟩
  refine ⟨chart, fun x y hdet hsolve => ⟨x, hdet, ?_⟩⟩
  funext i
  change (select i).elim y x = (MvPolynomial.eval x)
    ((select i).elim (A.adjugate.mulVec b) (fun j => MvPolynomial.X j * A.det)) /
      (MvPolynomial.eval x) A.det
  cases select i with
  | inl j =>
    exact f06LinearPivotChartCoordinates A b x y hdet hsolve j
  | inr j =>
    change x j = (MvPolynomial.eval x) (MvPolynomial.X j * A.det) / (MvPolynomial.eval x) A.det
    rw [map_mul, MvPolynomial.eval_X, mul_div_cancel_right₀ _ hdet]

end PublicationFormalization.H1053
