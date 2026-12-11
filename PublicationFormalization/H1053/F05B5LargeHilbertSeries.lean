module

public import PublicationFormalization.H1053.F05B5LargeArithmetic
public import PublicationFormalization.H1053.F05B5FiniteCubicMaxRank

open scoped BigOperators

namespace PublicationFormalization.H1053

/-- For every square/cube profile with at least twenty variables the large
margins replace the finite table in the same mixed-rank construction. -/
public theorem f05B5Large_coverChoices {K : Type*} [Field K] [Infinite K]
    (squares cubes : Nat) (hn : 20 ≤ squares + cubes) : F05B5CoverChoices K squares cubes := by
  intro m l p
  dsimp only
  intro hw
  have hw' : f05B5Hilbert (squares + cubes - cubes) cubes 3 ≤
      m * f05B5Hilbert (squares + cubes - cubes) cubes 2 + l * (squares + cubes) + p := by
    rw [Nat.add_sub_cancel]
    simpa [Nat.add_comm] using hw
  refine f05B5Cubic_cover_of_bounds squares cubes m l p (by omega) (by omega) ?_ ?_ hw
  · dsimp only [F05B5PositiveMarginBounds]
    intro s hs _ _ hcover
    exact f05B5Large_positiveLinear_strict _ _ s m l p hn (by omega) hs hcover
  · dsimp only [F05B5ConcreteMarginBounds]
    intro touch k hk ht hR hK
    exact f05B5Large_deficient_strict _ _ k m l p touch hn (by omega) hk ht hR hK hw'

/-- The actual characteristic-zero B ≤ 5 cubic-layer rank in unbounded
dimension. The list is arbitrary, including repeated and inactive degrees. -/
public theorem f05B5Large_lateRankWitness {K ι : Type*}
    [Field K] [Infinite K] [CharZero K] [Fintype ι]
    (squares cubes : Nat) (hn : 20 ≤ squares + cubes) (b : ι → Nat) (hb : ∀ i, b i ≤ 5) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    F06LateRankWitness K cs b (cs.sum - 3) :=
  f05B5CubicLateRankWitness_of_cover squares cubes (by omega) (f05B5Large_coverChoices squares cubes hn) b hb

/-- The entire Hilbert series for the unreduced ordered list is valid
on a single nonempty open coefficient set, in every degree. -/
public theorem f05B5Large_genericHilbertSeries {K ι : Type*}
    [Field K] [Infinite K] [CharZero K] [Fintype ι]
    (squares cubes : Nat) (hn : 20 ≤ squares + cubes) (b : ι → Nat) (hb : ∀ i, b i ≤ 5) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    let cap := exponentOfList cs.length cs
    let degree (i : ι) := cs.sum - b i
    ∃ p : MvPolynomial (F06CoefficientIndex cap degree) K,
      (∃ x, MvPolynomial.eval x p ≠ 0) ∧
      ∀ x, MvPolynomial.eval x p ≠ 0 → ∀ T : Nat,
        let Q := f06BaselinePolynomial cs * (1 - ∑ i : ι, Polynomial.X ^ (cs.sum - b i))
        Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin cs.length) K T ⧸
          f06IdealDegreeRelations cap T (f06FamilyFromCoefficients cap degree x)) =
          if ∀ j : Fin (T + 1), 0 < Q.coeff j then (Q.coeff T).toNat else 0 :=
  f05B5GenericHilbertSeries_of_cubicWitness squares cubes (by omega) b hb
    (f05B5Large_lateRankWitness squares cubes hn b hb)

end PublicationFormalization.H1053
