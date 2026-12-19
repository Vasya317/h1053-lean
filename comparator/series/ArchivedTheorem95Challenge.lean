module

public import PublicationFormalization.H1053.OneRelationLayerRank
public import PublicationFormalization.H1053.OneRelationSeriesFromPrefix
public import PublicationFormalization.H1053.PrimeEarlyWindowManuscript
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace PublicationFormalization.H1053

open scoped BigOperators Matrix

variable {K : Type*} [Field K] {n : Nat}
variable {I : Type} [Fintype I] {G : I → Type} [∀ i, Fintype (G i)]
local notation "S" => MvPolynomial (Fin n) K
local notation "H" => MvPolynomial.homogeneousSubmodule (Fin n) K
local notation "layer" => h1053ImageLayer
attribute [local instance] MvPolynomial.gradedAlgebra

set_option warningAsError false

public theorem h1053CompanionTheorem95 [Infinite K]
    (J : Ideal S) (hJ : J.IsHomogeneous H) [FiniteDimensional K (S ⧸ J)]
    (f : S) (hn : 3≤n) (N δ r : Nat) (hN : 2*(δ+r)<N)
    (hr : 1≤r ∧ r+2≤δ) (hf : f.IsHomogeneous δ) (hf0 : f≠0)
    (b : I → Nat) (hb : ∀ i, b i≤δ+r)
    (hwindow : ∀ d≤δ+r, ∀ x : S, x.IsHomogeneous d → (x∈J ↔ f∣x))
    (hann : ∀ x : S ⧸ J, (∀ j, x*Ideal.Quotient.mk J (MvPolynomial.X j)=0) →
      x∈layer (Ideal.Quotient.mkₐ K J) N)
    (hdim : Module.finrank K (layer (Ideal.Quotient.mkₐ K J) N)=1) :
    let d := fun i => N-b i
    let A := layer (Ideal.Quotient.mkₐ K J)
    let bas := fun i => Module.finBasis K (A (d i))
    let Q := h1053WindowBaseSeries J N*∏ i : I, (1-Polynomial.X^(d i))
    ∃ P : MvPolynomial (Σ i, Fin (Module.finrank K (A (d i)))) K,
      P≠0 ∧ (∃ z, MvPolynomial.eval z P≠0) ∧
      ∀ z, MvPolynomial.eval z P≠0 → ∀ T,
        Module.finrank K (F06IdealLayerQuotient
          (J ⊔ Ideal.span (Set.range (h1053LateFamilyFromCoordinates J d bas z))) T)=
          if ∀ j : Fin (T+1), 0<Q.coeff j then (Q.coeff T).toNat else 0 := by
  sorry

end PublicationFormalization.H1053
