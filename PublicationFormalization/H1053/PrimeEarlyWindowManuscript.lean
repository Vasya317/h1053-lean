module

public import PublicationFormalization.H1053.PrimeEarlyWindowComplete
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace PublicationFormalization.H1053

open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K] {m : Nat}
local notation "Poly" => MvPolynomial (Fin m) K
local notation "layer" => h1053ImageLayer

/-- The actual base Hilbert polynomial, not a polynomial supplied by
the caller together with a coefficient hypothesis. -/
@[expose] public noncomputable def h1053WindowBaseSeries (J : Ideal Poly) (N : Nat) :
    Polynomial ℤ :=
  ∑ t ∈ Finset.range (N+1), Polynomial.monomial t
    (Module.finrank K (F06IdealLayerQuotient J t) : ℤ)

public theorem h1053WindowBaseSeries_coeff (J : Ideal Poly)
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) K))
    [FiniteDimensional K (Poly ⧸ J)] (N : Nat)
    (hann : ∀ x : Poly ⧸ J, (∀ j, x*Ideal.Quotient.mk J (MvPolynomial.X j)=0) →
      x∈layer (Ideal.Quotient.mkₐ K J) N) (t : Nat) :
    (h1053WindowBaseSeries J N).coeff t =
      (Module.finrank K (F06IdealLayerQuotient J t) : ℤ) := by
  rw [h1053WindowBaseSeries,Polynomial.finsetSum_coeff]
  by_cases ht : t∈Finset.range (N+1)
  · rw [Finset.sum_eq_single_of_mem t ht]
    · exact Polynomial.coeff_monomial_same _ _
    · intro j _ hne
      exact Polynomial.coeff_monomial_of_ne _ hne.symm
  · have hi : N<t := by simpa using ht
    have hz : Module.finrank K (F06IdealLayerQuotient J t) = 0 := by
      rw [(h1053IdealLayerEquiv J t).finrank_eq,
        h1053QuotientLayers_zero_above_socle J hJ N hann t hi,finrank_bot]
    rw [hz,Nat.cast_zero]
    exact Finset.sum_eq_zero (fun j hj => Polynomial.coeff_monomial_of_ne _ (by
      intro h
      exact ht (h.symm ▸ hj)))

/-- R-ef110 using the actual Hilbert series, with no independently
supplied trace, bases, disjointness condition or coefficient hypothesis.
Extra factors above the socle are included on the right. -/
public theorem h1053GeometricallyPrimeWindow_manuscript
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
  let A := layer (Ideal.Quotient.mkₐ K J)
  let top : A N ≃ₗ[K] K :=
    LinearEquiv.ofFinrankEq _ _ (hdim.trans (Module.finrank_self K).symm)
  obtain ⟨trace,htr⟩ := top.toLinearMap.exists_extend
  let x : A N := top.symm 1
  have hx : trace (x : Poly ⧸ J)=1 := by
    change (trace.comp (A N).subtype) x = 1
    rw [htr]
    exact top.apply_symm_apply 1
  exact h1053GeometricallyPrimeWindow_withHighFactors
    J P hJ N B hN b hb hPJ hprime hagree trace hann hdim
    ⟨x,x.property,hx.trans_ne one_ne_zero⟩
    (fun i => Module.finBasis K (A (N-b i))) (h1053WindowBaseSeries J N)
    (h1053WindowBaseSeries_coeff J hJ N hann)

#print axioms h1053WindowBaseSeries_coeff
#print axioms h1053GeometricallyPrimeWindow_manuscript

end PublicationFormalization.H1053
