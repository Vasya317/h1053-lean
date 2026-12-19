module

public import PublicationFormalization.H1053.FixedRegularSocle
public import PublicationFormalization.H1053.LowProductsManuscriptScopeR2
public import PublicationFormalization.H1053.PrimeEarlyWindowManuscript
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace PublicationFormalization.H1053

open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K I : Type*} [Field K] [Infinite K] [Fintype I]

set_option warningAsError false

public theorem h1053CompanionTheorem94 (cs : List Nat)
    (_n : 3 ≤ cs.length) (G : Fin cs.length → MvPolynomial (Fin cs.length) K)
    (hg : ∀ i, (G i).IsHomogeneous (cs[i.val]+1))
    (_hdeg : ∀ i : Fin cs.length, 2 ≤ cs[i.val]+1)
    (hr : RingTheory.Sequence.IsRegular (MvPolynomial (Fin cs.length) K) (List.ofFn G))
    (δ : Nat) (hmin : ∀ i : Fin cs.length, δ ≤ cs[i.val]+1) (hN : 2*δ < cs.sum)
    (b : I → Nat) (hb : ∀ i, b i ≤ δ)
    (havoid : ∀ a c, 0 < a → 0 < c → a+c = δ →
      ∀ p ∈ MvPolynomial.homogeneousSubmodule (Fin cs.length) (AlgebraicClosure K) a,
      ∀ q ∈ MvPolynomial.homogeneousSubmodule (Fin cs.length) (AlgebraicClosure K) c,
      p*q ∈ (Ideal.span (Set.range G)).map (MvPolynomial.map (algebraMap K (AlgebraicClosure K))) →
      p=0 ∨ q=0) :
    let J := Ideal.span (Set.range G)
    letI : FiniteDimensional K (MvPolynomial (Fin cs.length) K ⧸ J) :=
      (h1053FixedRegular_artinian_trace cs G hg hr).1
    let N := cs.sum
    let d (i : I) := N-b i
    let A := h1053ImageLayer (Ideal.Quotient.mkₐ K J)
    let bas (i : I) := Module.finBasis K (A (d i))
    let Q := h1053WindowBaseSeries J N * ∏ i : I, (1-Polynomial.X^(d i))
    ∃ P : MvPolynomial (Σ i, Fin (Module.finrank K (A (d i)))) K,
      P ≠ 0 ∧ (∃ z, MvPolynomial.eval z P ≠ 0) ∧
      ∀ z, MvPolynomial.eval z P ≠ 0 → ∀ T,
        Module.finrank K (F06IdealLayerQuotient
          (J ⊔ Ideal.span (Set.range (h1053LateFamilyFromCoordinates J d bas z))) T) =
          if ∀ j : Fin (T+1), 0 < Q.coeff j then (Q.coeff T).toNat else 0 := by
  sorry

end PublicationFormalization.H1053
