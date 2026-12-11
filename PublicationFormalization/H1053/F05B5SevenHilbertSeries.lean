module

public import PublicationFormalization.H1053.F05B5SevenReplay

open scoped BigOperators

namespace PublicationFormalization.H1053

variable {K ι : Type*} [Field K] [Infinite K] [CharZero K] [Fintype ι]

/-- All degrees on the seven-variable boundary profile with four cubic
and three quadratic truncations. The coefficient tuple is common to
all degrees and every finite list with `b ≤ 5` is allowed. -/
public theorem f05B5Seven_genericHilbertSeries (b : ι → Nat) (hb : ∀ i, b i ≤ 5) :
    let cs := f05B5SevenCaps
    let cap := exponentOfList cs.length cs
    let degree (i : ι) := cs.sum - b i
    ∃ p : MvPolynomial (F06CoefficientIndex cap degree) K,
      (∃ x, MvPolynomial.eval x p ≠ 0) ∧
      ∀ x, MvPolynomial.eval x p ≠ 0 → ∀ T : Nat,
        let Q := f06BaselinePolynomial cs * ∏ i : ι, (1 - Polynomial.X ^ (cs.sum - b i))
        Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin cs.length) K T ⧸
          f06IdealDegreeRelations cap T (f06FamilyFromCoefficients cap degree x)) =
          if ∀ j : Fin (T + 1), 0 < Q.coeff j then (Q.coeff T).toNat else 0 := by
  by_cases hmax : ∃ i, b i = 5
  · apply f06MixedHilbertSeries_of_nonlinearWitnesses (K := K) 3 4 b 5
      (by decide) hb hmax (by decide)
    intro u hu hu' _
    have h : u = 3 := by omega
    subst u
    exact f05B5Seven_lateRankWitness b hb
  · have h4 (i : ι) : b i ≤ 4 := by
      have hn : b i ≠ 5 := fun hi => hmax ⟨i, hi⟩
      have h := hb i
      omega
    exact f06MixedHilbertSeries_boundedByFour (K := K) 3 4 b 4 (by decide) h4 (by decide)

end PublicationFormalization.H1053
