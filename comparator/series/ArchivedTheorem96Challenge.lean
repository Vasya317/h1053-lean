module

public import PublicationFormalization.H1053.EarlyRelationTraceMargins
public import PublicationFormalization.H1053.OneRelationSeriesFromPrefix
public import PublicationFormalization.H1053.F06HilbertSeries
public import PublicationFormalization.H1053.PrimeEarlyWindowManuscript
import Mathlib.Algebra.CharZero.Infinite

open scoped BigOperators Matrix

namespace PublicationFormalization.H1053

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K I : Type*} [Field K] [Fintype I] {n : Nat}
variable {G : I → Type*} [∀ i, Fintype (G i)]
local notation "P" => MvPolynomial (Fin n) K
local notation "H" => MvPolynomial.homogeneousSubmodule (Fin n) K
local notation "layer" => h1053ImageLayer

set_option warningAsError false

public theorem h1053CompanionTheorem96 [CharZero K]
    (J : Ideal P) (hJ : J.IsHomogeneous H) [FiniteDimensional K (P ⧸ J)]
    (j : Fin n) (N B : Nat) (hN : 2*B<N)
    (b : I → Nat) (hb : ∀ i, b i≤B) (imax : I) (hmax : b imax=B)
    (hupper : ∀ u, B/2<u → u≤B →
      (∑ i : {i // u≤b i}, Module.finrank K (F06IdealLayerQuotient J (b i.val-u)))+
        Module.finrank K (F06IdealLayer J B)≤Module.finrank K (F06IdealLayerQuotient J u))
    (hcentre : Module.finrank K (F06IdealLayerQuotient J (B/2))+
      Module.finrank K (F06IdealLayer J B)≤Nat.choose (n+(B-B/2)-1) (B-B/2))
    (hann : ∀ x : P ⧸ J, (∀ j, x*Ideal.Quotient.mk J (MvPolynomial.X j)=0) →
      x∈layer (Ideal.Quotient.mkₐ K J) N)
    (hdim : Module.finrank K (layer (Ideal.Quotient.mkₐ K J) N)=1) :
    let d := fun i => N-b i
    let A := layer (Ideal.Quotient.mkₐ K J)
    let bas := fun i => Module.finBasis K (A (d i))
    let Q := h1053WindowBaseSeries J N*(1-∑ i : I, Polynomial.X^(d i))
    ∃ P₁ : MvPolynomial (Σ i, Fin (Module.finrank K (A (d i)))) K,
      P₁≠0 ∧ (∃ z, MvPolynomial.eval z P₁≠0) ∧
      ∀ z, MvPolynomial.eval z P₁≠0 → ∀ T,
        Module.finrank K (F06IdealLayerQuotient
          (J ⊔ Ideal.span (Set.range (h1053LateFamilyFromCoordinates J d bas z))) T)=
          if ∀ j : Fin (T+1), 0<Q.coeff j then (Q.coeff T).toNat else 0 := by
  sorry

end PublicationFormalization.H1053
