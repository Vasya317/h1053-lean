module

public import PublicationFormalization.H1053.F06B4LowDimension
public import PublicationFormalization.H1053.F05B6LargeHilbertSeries

open scoped BigOperators

namespace PublicationFormalization.H1053

/-- Both nonempty opens in the manuscript's width-four theorem. The caps are
the defining degrees minus one. Both conclusions use the truncated sum
formula, not just its product-form equivalent. -/
public theorem h1053SmallGeneralFactors_manuscript {K ι : Type*}
    [Field K] [CharZero K] [Infinite K] [Fintype ι]
    (cs : List Nat) (hcs : ∀ c ∈ cs, 1 ≤ c) (b : ι → Nat)
    (B : Nat) (hB : B ≤ 4) (hN : 2 * B < cs.sum) (hb : ∀ i, b i ≤ B) :
    F06MixedHilbertSumFormula K cs b ∧
      (let d := f06JointDegrees cs b
       let cap := f06WideCap cs.length (cs.sum + 1)
       let Q := f06BaselinePolynomial cs * (1 - ∑ i : ι, Polynomial.X ^ (cs.sum - b i))
       ∃ p : MvPolynomial (F06CoefficientIndex cap d) K,
         (∃ x, MvPolynomial.eval x p ≠ 0) ∧ ∀ y, MvPolynomial.eval y p ≠ 0 →
           let G := f06FamilyFromCoefficients cap d y
           let J := Ideal.span (Set.range G)
           RingTheory.Sequence.IsRegular (MvPolynomial (Fin cs.length) K) (List.ofFn (G ∘ Sum.inl)) ∧
           ∀ T, Module.finrank K (F06IdealLayerQuotient J T) =
             if ∀ j : Fin (T + 1), 0 < Q.coeff j then (Q.coeff T).toNat else 0) := by
  classical
  constructor
  · obtain ⟨p, hp, hform⟩ := f06MonomialHilbert_boundedByFour (K := K) cs hcs b B hB hN hb
    exact ⟨p, hp, fun x hx T =>
      (hform x hx T).trans (f06Baseline_positiveTruncation_product_eq_sum cs b hN hb T)⟩
  · obtain ⟨p, hp, hform⟩ := f06JointRegularHilbert_boundedByFour (K := K) cs hcs b B hB hN hb
    refine ⟨p, hp, fun y hy => ⟨(hform y hy).1, fun T => ?_⟩⟩
    exact ((hform y hy).2 T).trans (f06Baseline_positiveTruncation_product_eq_sum cs b hN hb T)

#print axioms h1053SmallGeneralFactors_manuscript

end PublicationFormalization.H1053
