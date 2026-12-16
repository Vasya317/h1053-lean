module

public import PublicationFormalization.H1053.F06B4LowDimension
public import PublicationFormalization.H1053.F05B6LargeHilbertSeries

set_option warningAsError false

open scoped BigOperators

namespace H1053Companion

open PublicationFormalization.H1053

public theorem theorem_6_3 {K ι : Type*}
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
  sorry

end H1053Companion
