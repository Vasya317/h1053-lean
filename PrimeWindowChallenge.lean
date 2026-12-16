module

public import PublicationFormalization.H1053.PrimeEarlyWindowComplete
import Mathlib.LinearAlgebra.Basis.VectorSpace

set_option warningAsError false

namespace PublicationFormalization.H1053

open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K] {m : Nat}
local notation "Poly" => MvPolynomial (Fin m) K
local notation "layer" => h1053ImageLayer

@[expose] public noncomputable def h1053WindowBaseSeries (J : Ideal Poly) (N : Nat) :
    Polynomial ℤ :=
  ∑ t ∈ Finset.range (N+1), Polynomial.monomial t
    (Module.finrank K (F06IdealLayerQuotient J t) : ℤ)

public theorem h1053CompanionTheorem92
    {L I E : Type*} [Field L] [Algebra K L] [Infinite K] [Fintype I] [Fintype E]
    (J P : Ideal Poly) (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) K))
    [FiniteDimensional K (Poly ⧸ J)] (N B : Nat) (hN : 2*B<N)
    (b : I → Nat) (hb : ∀ i, b i≤B) (hPJ : P≤J)
    (hprime : (P.map (MvPolynomial.map (algebraMap K L))).IsPrime)
    (hagree : ∀ d≤B, ∀ f ∈ MvPolynomial.homogeneousSubmodule (Fin m) K d, f∈J → f∈P)
    (hann : ∀ x : Poly ⧸ J, (∀ j, x*Ideal.Quotient.mk J (MvPolynomial.X j)=0) →
      x∈layer (Ideal.Quotient.mkₐ K J) N)
    (hdim : Module.finrank K (layer (Ideal.Quotient.mkₐ K J) N)=1) :
    let d := fun i => N-b i
    let A := layer (Ideal.Quotient.mkₐ K J)
    let bas := fun i => Module.finBasis K (A (d i))
    let Q := h1053WindowBaseSeries J N * ∏ i : I, (1-Polynomial.X^(d i))
    ∃ C : MvPolynomial (Σ i, Fin (Module.finrank K (A (d i)))) K,
      C≠0 ∧ (∃ z, MvPolynomial.eval z C≠0) ∧
      ∀ z, MvPolynomial.eval z C≠0 →
      ∀ (g : E → Poly) (e : E → Nat), (∀ i, N<e i) →
      (∀ i, (g i).IsHomogeneous (e i)) → ∀ T,
        let R := Q*∏ i : E, (1-Polynomial.X^(e i))
        Module.finrank K (F06IdealLayerQuotient
          (J ⊔ Ideal.span (Set.range
            (Sum.elim (h1053LateFamilyFromCoordinates J d bas z) g))) T) =
          if ∀ j : Fin (T+1), 0<R.coeff j then (R.coeff T).toNat else 0 := by
  sorry

end PublicationFormalization.H1053
