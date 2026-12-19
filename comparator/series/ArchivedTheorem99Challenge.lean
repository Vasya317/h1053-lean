module

public import PublicationFormalization.H1053.RegularWindowOpen
public import PublicationFormalization.H1053.ProfileAlphaPrefix
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace PublicationFormalization.H1053

open scoped BigOperators Matrix

variable {K : Type} [Field K] {n m : Nat}
variable {I : Type} [Fintype I]
local notation "P" => MvPolynomial (Fin n) K
local notation "H" => MvPolynomial.homogeneousSubmodule (Fin n) K
local notation "layer" => h1053ImageLayer
attribute [local instance] MvPolynomial.gradedAlgebra

set_option warningAsError false

public theorem h1053CompanionTheorem99 [Infinite K]
    (J : Ideal P) (hJ : J.IsHomogeneous H) [FiniteDimensional K (P ⧸ J)]
    (G : Fin m → P) (N δ r : Nat) (hm : 2≤m) (hn : (2*m-1)*r+2*m≤n)
    (hN : 2*(δ+r)<N) (hδ : r+2≤δ)
    (b : I → Nat) (hb : ∀ i, b i≤δ+r)
    (hg : ∀ i, (G i).IsHomogeneous δ)
    (hG : RingTheory.Sequence.IsRegular P (List.ofFn G))
    (hAgree : ∀ t≤δ+r, F06IdealLayer J t=F06IdealLayer (Ideal.span (Set.range G)) t)
    (hann : ∀ x : P ⧸ J, (∀ j, x*Ideal.Quotient.mk J (MvPolynomial.X j)=0) →
      x∈layer (Ideal.Quotient.mkₐ K J) N)
    (htop : Module.finrank K (layer (Ideal.Quotient.mkₐ K J) N)=1) :
    let d := fun i => N-b i
    let A := layer (Ideal.Quotient.mkₐ K J)
    let bas := fun i => Module.finBasis K (A (d i))
    let Q := h1053WindowBaseSeries J N*∏ i : I, (1-Polynomial.X^(d i))
    ∃ P₀ : MvPolynomial (Σ i, Fin (Module.finrank K (A (d i)))) K,
      P₀≠0 ∧ (∃ z, MvPolynomial.eval z P₀≠0) ∧
      ∀ z, MvPolynomial.eval z P₀≠0 → ∀ T,
        Module.finrank K (F06IdealLayerQuotient
          (J ⊔ Ideal.span (Set.range (h1053LateFamilyFromCoordinates J d bas z))) T)=
          if ∀ j : Fin (T+1), 0<Q.coeff j then (Q.coeff T).toNat else 0 := by
  sorry

end PublicationFormalization.H1053
