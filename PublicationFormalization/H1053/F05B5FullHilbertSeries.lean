module

public import PublicationFormalization.H1053.F05B5ResidualLUAssembly
public import PublicationFormalization.H1053.F05B5LargeHilbertSeries

open scoped BigOperators

namespace PublicationFormalization.H1053

/-- All square/cube multiplicities for B=5 and N>10. No finite-profile or
rank-witness assumption is left. -/
public theorem f05B5Full_lateRankWitness {K ι : Type*}
    [Field K] [Infinite K] [CharZero K] [Fintype ι]
    (squares cubes : Nat) (hN : 11 ≤ 2 * cubes + squares) (b : ι → Nat) (hb : ∀ i, b i ≤ 5) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    F06LateRankWitness K cs b (cs.sum - 3) := by
  by_cases hn : 20 ≤ squares + cubes
  · exact f05B5Large_lateRankWitness squares cubes hn b hb
  · exact f05B5Finite_lateRankWitness squares cubes (by omega) (by omega) hN b hb

/-- The sum formula of §736 for every permitted B≤5 and fixed list,
including bases of socle ≤10 when B<5, on a single nonempty open set. -/
public theorem f06MixedHilbertSeries_boundedByFive {K ι : Type*}
    [Field K] [Infinite K] [CharZero K] [Fintype ι]
    (squares cubes : Nat) (b : ι → Nat) (B : Nat) (hN : 2 * B < 2 * cubes + squares)
    (hb : ∀ i, b i ≤ B) (h5 : B ≤ 5) :
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    let cap := exponentOfList cs.length cs
    let degree (i : ι) := cs.sum - b i
    ∃ p : MvPolynomial (F06CoefficientIndex cap degree) K,
      (∃ x, MvPolynomial.eval x p ≠ 0) ∧
      ∀ x, MvPolynomial.eval x p ≠ 0 → ∀ T : Nat,
        let Q := f06BaselinePolynomial cs * (1 - ∑ i : ι, Polynomial.X ^ (cs.sum - b i))
        Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin cs.length) K T ⧸
          f06IdealDegreeRelations cap T (f06FamilyFromCoefficients cap degree x)) =
          if ∀ j : Fin (T + 1), 0 < Q.coeff j then (Q.coeff T).toNat else 0 := by
  by_cases hB : B = 5
  · subst B
    exact f05B5GenericHilbertSeries_of_cubicWitness squares cubes (by omega) b hb
      (f05B5Full_lateRankWitness squares cubes (by omega) b hb)
  · obtain ⟨p,hp,hf⟩ := f06MixedHilbertSeries_boundedByFour (K := K) squares cubes b B hN hb (by omega)
    let cs := List.replicate cubes 2 ++ List.replicate squares 1
    have hsum : cs.sum = 2 * cubes + squares := by simp [cs, Nat.mul_comm]
    refine ⟨p,hp,fun x hx T => ?_⟩
    exact (hf x hx T).trans (f06Baseline_positiveTruncation_product_eq_sum cs b (by omega) hb T)

end PublicationFormalization.H1053
