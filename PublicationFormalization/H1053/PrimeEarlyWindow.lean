module

public import PublicationFormalization.H1053.FreeWindowCommon
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.LinearAlgebra.Dimension.Free

namespace PublicationFormalization.H1053

open scoped BigOperators TensorProduct

section Extension

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Extending the coefficients to a field and contracting again does
not introduce any new relation in the original polynomial ring. -/
public theorem h1053PolynomialIdeal_contract_extension {K L σ : Type*}
    [Field K] [Field L] [Algebra K L] (J : Ideal (MvPolynomial σ K)) :
    (J.map (MvPolynomial.map (algebraMap K L))).comap (MvPolynomial.map (algebraMap K L))=J := by
  let R := MvPolynomial σ K
  let S := L ⊗[K] R
  let e : S ≃ₐ[L] MvPolynomial σ L := MvPolynomial.algebraTensorAlgEquiv K L
  let _ : Module.FaithfullyFlat R S :=
    .of_linearEquiv _ _ (Algebra.TensorProduct.commRight K R L).symm.toLinearEquiv
  have he : e.toRingEquiv.toRingHom.comp (algebraMap R S)=MvPolynomial.map (algebraMap K L) := by
    apply RingHom.ext
    intro p
    change e (1 ⊗ₜ[K] p)=_
    change (MvPolynomial.algebraTensorAlgEquiv K L) (1 ⊗ₜ[K] p) = _
    rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
  rw [←he,←Ideal.map_map,←Ideal.comap_comap]
  rw [Ideal.comap_map_of_bijective e.toRingEquiv.toRingHom e.bijective]
  exact Ideal.comap_map_eq_self_of_faithfullyFlat J

/-- Geometric primality implies primality over the original coefficient
field by contracting the extended ideal, not by comparing sampled products. -/
public theorem h1053PrimeWindow_descends {K L σ : Type*}
    [Field K] [Field L] [Algebra K L] (J : Ideal (MvPolynomial σ K))
    (hp : (J.map (MvPolynomial.map (algebraMap K L))).IsPrime) : J.IsPrime := by
  let _ : (J.map (MvPolynomial.map (algebraMap K L))).IsPrime := hp
  rw [←h1053PolynomialIdeal_contract_extension (L := L) J]
  exact Ideal.comap_isPrime (MvPolynomial.map (algebraMap K L))
    (J.map (MvPolynomial.map (algebraMap K L)))

end Extension

section Fixed

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K I : Type*} [Field K] {m : Nat} {G : I → Type*}

local notation "Poly" => MvPolynomial (Fin m) K
local notation "layer" => h1053ImageLayer

/-- Agreement with a prime early ideal through the entire window makes
every low product needed in the fixed-quotient argument survive. -/
public theorem h1053LowProductsSurvive_of_primeWindow (J P : Ideal Poly) (B : Nat)
    (hPJ : P≤J) (hP : P.IsPrime)
    (hagree : ∀ d≤B, ∀ f ∈ MvPolynomial.homogeneousSubmodule (Fin m) K d, f∈J → f∈P) :
    h1053LowProductsSurvive J B := by
  apply h1053LowProductsSurvive_intro
  intro r s hrs x y hx hy hx0 hy0
  obtain ⟨f,hf,rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨g,hg,rfl⟩ := Submodule.mem_map.mp hy
  intro h
  have H : f*g∈J := Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using h)
  have hprod : f*g∈P := hagree (r+s) hrs _ (MvPolynomial.IsHomogeneous.mul hf hg) H
  rcases hP.mem_or_mem hprod with ff | gg
  · exact hx0 (Ideal.Quotient.eq_zero_iff_mem.mpr (hPJ ff))
  · exact hy0 (Ideal.Quotient.eq_zero_iff_mem.mpr (hPJ gg))

/-- R-ef110. A geometrically prime early window on a fixed graded
Artinian Gorenstein quotient gives the full positive truncation for one
simultaneously generic finite nonempty list. The Gorenstein premises are
the actual socle and trace premises, not an assumed late rank. -/
public theorem h1053GeometricallyPrimeWindow_truncatedHilbertSeries
    {L : Type*} [Field L] [Algebra K L] [Infinite K] [Fintype I] [Nonempty I]
    [∀ i, Fintype (G i)]
    (J P : Ideal Poly) (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) K))
    [FiniteDimensional K (Poly ⧸ J)] (N B : Nat) (hN : 2*B<N)
    (b : I → Nat) (hb : ∀ i, b i≤B) (hPJ : P≤J)
    (hprime : (P.map (MvPolynomial.map (algebraMap K L))).IsPrime)
    (hagree : ∀ d≤B, ∀ f ∈ MvPolynomial.homogeneousSubmodule (Fin m) K d, f∈J → f∈P)
    (trace : (Poly ⧸ J) →ₗ[K] K)
    (hdis : ∀ t<N, Disjoint (layer (Ideal.Quotient.mkₐ K J) t)
      (layer (Ideal.Quotient.mkₐ K J) N))
    (hann : ∀ x : Poly ⧸ J, (∀ j, x*Ideal.Quotient.mk J (MvPolynomial.X j)=0) →
      x∈layer (Ideal.Quotient.mkₐ K J) N)
    (hdim : Module.finrank K (layer (Ideal.Quotient.mkₐ K J) N)=1)
    (htrace : ∃ x∈layer (Ideal.Quotient.mkₐ K J) N, trace x≠0)
    (bas : (i : I) → Module.Basis (G i) K (layer (Ideal.Quotient.mkₐ K J) (N-b i)))
    (H : Polynomial ℤ) (hH : ∀ t, H.coeff t=Module.finrank K (F06IdealLayerQuotient J t)) :
    let d := fun i => N-b i
    let Q := H*∏ i : I, (1-Polynomial.X^(d i))
    ∃ C : MvPolynomial (Σ i, G i) K, C≠0 ∧ (∃ z, MvPolynomial.eval z C≠0) ∧
      ∀ z, MvPolynomial.eval z C≠0 → ∀ T,
        Module.finrank K (F06IdealLayerQuotient
          (J ⊔ Ideal.span (Set.range (h1053LateFamilyFromCoordinates J d bas z))) T) =
          if ∀ j : Fin (T+1), 0<Q.coeff j then (Q.coeff T).toNat else 0 :=
  h1053TruncatedHilbertSeries_of_low_products J hJ N B hN b hb trace hdis hann hdim htrace
    (h1053LowProductsSurvive_of_primeWindow J P B hPJ (h1053PrimeWindow_descends P hprime) hagree)
    bas H hH

end Fixed

#print axioms h1053PolynomialIdeal_contract_extension
#print axioms h1053PrimeWindow_descends
#print axioms h1053GeometricallyPrimeWindow_truncatedHilbertSeries

end PublicationFormalization.H1053
