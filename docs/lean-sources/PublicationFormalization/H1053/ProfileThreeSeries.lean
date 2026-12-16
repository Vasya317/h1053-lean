module

public import PublicationFormalization.H1053.ProfileThreeOpen
public import PublicationFormalization.H1053.ProfileAlphaSeries
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace PublicationFormalization.H1053

open scoped BigOperators Matrix

variable {K : Type} [Field K] {n : Nat}
variable {I : Type} [Fintype I]
local notation "S" => MvPolynomial (Fin n) K
local notation "H" => MvPolynomial.homogeneousSubmodule (Fin n) K
local notation "layer" => h1053ImageLayer
attribute [local instance] MvPolynomial.gradedAlgebra

set_option maxHeartbeats 1600000 in
private theorem three_prefix [Infinite K]
    (J : Ideal S) (hJ : J.IsHomogeneous H) [FiniteDimensional K (S ⧸ J)]
    (hn : 21≤n) (N δ : Nat) (hN : 2*(δ+3)<N) (hδ : 5≤δ)
    (b m : I → Nat) (hb : ∀ i, b i≤δ+3) (imax : I) (hmax : b imax=δ+3)
    (hfree : ∀ t<δ, F06IdealLayer J t=⊥)
    (hprofile : ∀ j≤3, Module.finrank K (F06IdealLayer J (δ+j))=3*Nat.choose (n+j-1) j)
    (trace : (S ⧸ J) →ₗ[K] K)
    (hdis : ∀ d<N, Disjoint (layer (Ideal.Quotient.mkₐ K J) d) (layer (Ideal.Quotient.mkₐ K J) N))
    (hann : ∀ x : S ⧸ J, (∀ j, x*Ideal.Quotient.mk J (MvPolynomial.X j)=0) →
      x∈layer (Ideal.Quotient.mkₐ K J) N)
    (htop : Module.finrank K (layer (Ideal.Quotient.mkₐ K J) N)=1)
    (htrace : ∃ x∈layer (Ideal.Quotient.mkₐ K J) N,trace x≠0)
    (bas : ∀ i, Module.Basis (Fin (m i)) K (layer (Ideal.Quotient.mkₐ K J) (N-b i)))
    (L : Nat) (hL : L≤N-(δ+3)/2) :
    let d := fun i => N-b i
    let h := fun T => Module.finrank K (F06IdealLayerQuotient J T)
    ∃ P : MvPolynomial (Σ i, Fin (m i)) K, (∃ z, MvPolynomial.eval z P≠0) ∧
      ∀ z, MvPolynomial.eval z P≠0 →
        Module.finrank K (F06IdealLayerQuotient
          (J ⊔ Ideal.span (Set.range (h1053LateFamilyFromCoordinates J d bas z))) L)=
          h L-∑ i : {i // d i≤L}, h (L-d i.val) := by
  apply h1053Profile_prefixCoefficientOfTraceOpen J hJ N (δ+3) hN b m hb imax hmax
    trace hdis hann htop htrace bas L hL
  intro Act u hmid hu ub hamax μ h p T _ _ F hind q hq U late e
  let B := δ+3
  let V := ↥(J.restrictScalars K ⊓ H B : Submodule K S)
  let : Module.Finite K (H B) := Module.Finite.iff_fg.mpr
    (MvPolynomial.homogeneousSubmodule_fg (Fin n) K B)
  let : Module.Finite K V := Module.Finite.of_injective
    (Submodule.inclusion (inf_le_right : J.restrictScalars K ⊓ H B ≤ H B))
    (fun x y hxy => Subtype.ext (congrArg (fun z : H B => z.val) hxy))
  have hcap : ∀ i : Act, b i.val≤N := fun i => (hb i.val).trans (by omega)
  have ix : Fin n := ⟨0,by omega⟩
  exact h1053Profile_traceOpenOfQuotientOpen (I := Act) (u := u) (N := N)
    J (fun i => b i.val) (fun i => m i.val) ub hcap trace hdis hann htop htrace F q hq U late e
    (fun C => h1053ProfileThree_openLayer (I := Act) J hJ ix MonomialOrder.lex hn δ u N hδ hN
      hmid hu (fun i => b i.val) (fun i => m i.val) ub (fun i => hb i.val) hamax
      hfree hprofile htop hann (Module.finBasis K V) F hind q hq U C e)

/-- Complete three-layer formula for an arbitrary finite family of late
shifts in the numerical ideal profile. The same nonempty open, in the
original fixed coefficient bases, witnesses all degrees at once. -/
public theorem h1053ProfileThree_truncatedHilbertSeries [Infinite K]
    (J : Ideal S) (hJ : J.IsHomogeneous H) [FiniteDimensional K (S ⧸ J)]
    (hn : 21≤n) (N δ : Nat) (hN : 2*(δ+3)<N) (hδ : 5≤δ)
    (b m : I → Nat) (hb : ∀ i, b i≤δ+3)
    (hfree : ∀ t<δ, F06IdealLayer J t=⊥)
    (hprofile : ∀ j≤3, Module.finrank K (F06IdealLayer J (δ+j))=3*Nat.choose (n+j-1) j)
    (trace : (S ⧸ J) →ₗ[K] K)
    (hdis : ∀ d<N, Disjoint (layer (Ideal.Quotient.mkₐ K J) d) (layer (Ideal.Quotient.mkₐ K J) N))
    (hann : ∀ x : S ⧸ J, (∀ j, x*Ideal.Quotient.mk J (MvPolynomial.X j)=0) →
      x∈layer (Ideal.Quotient.mkₐ K J) N)
    (htop : Module.finrank K (layer (Ideal.Quotient.mkₐ K J) N)=1)
    (htrace : ∃ x∈layer (Ideal.Quotient.mkₐ K J) N,trace x≠0)
    (bas : ∀ i, Module.Basis (Fin (m i)) K (layer (Ideal.Quotient.mkₐ K J) (N-b i)))
    (P0 : Polynomial ℤ) (hP0 : ∀ t, P0.coeff t=Module.finrank K (F06IdealLayerQuotient J t)) :
    let d := fun i => N-b i
    let Q := P0*∏ i : I, (1-Polynomial.X^(d i))
    ∃ P : MvPolynomial (Σ i, Fin (m i)) K, P≠0 ∧ (∃ z, MvPolynomial.eval z P≠0) ∧
      ∀ z, MvPolynomial.eval z P≠0 → ∀ T,
        Module.finrank K (F06IdealLayerQuotient
          (J ⊔ Ideal.span (Set.range (h1053LateFamilyFromCoordinates J d bas z))) T)=
          if ∀ j : Fin (T+1), 0<Q.coeff j then (Q.coeff T).toNat else 0 := by
  classical
  by_cases hmax : ∃ i, b i=δ+3
  · obtain ⟨imax,hmax⟩ := hmax
    have hfree' (t : Nat) (ht : t<δ) (x : S) (hx : x.IsHomogeneous t) (hxJ : x∈J) : x=0 := by
      let v : H t := ⟨x,hx⟩
      have hv : v∈F06IdealLayer J t := hxJ
      rw [hfree t ht,Submodule.mem_bot] at hv
      exact congrArg Subtype.val hv
    let C := N-(δ+3)/2
    have hcentre := h1053OneRelation_centralLoad J (by omega) N (δ+3) δ hN
      (by omega) b imax hmax hfree' trace hdis hann htop htrace
    exact h1053TruncatedHilbertSeries_of_prefixRankOpens J N (δ+3) C hN (Nat.sub_le ..)
      b hb bas P0 hP0 hcentre
      (three_prefix J hJ hn N δ hN hδ b m hb imax hmax hfree hprofile trace hdis hann htop htrace bas)
  · have hb' (i : I) : b i≤δ+2 := by
      by_contra! h
      have h' := hb i
      exact hmax ⟨i,by omega⟩
    exact h1053ProfileAlpha_truncatedHilbertSeries J hJ (by omega) N δ (by omega) (by omega)
      b m hb' hfree (fun j hj => hprofile j (by omega)) trace hdis hann htop htrace bas P0 hP0

/-- Manuscript statement with the trace and the fixed full bases chosen
from the actual homogeneous quotient, not additional hypotheses. -/
public theorem h1053ProfileThree_manuscript [Infinite K]
    (J : Ideal S) (hJ : J.IsHomogeneous H) [FiniteDimensional K (S ⧸ J)]
    (hn : 21≤n) (N δ : Nat) (hN : 2*(δ+3)<N) (hδ : 5≤δ)
    (b : I → Nat) (hb : ∀ i, b i≤δ+3)
    (hfree : ∀ t<δ, F06IdealLayer J t=⊥)
    (hprofile : ∀ j≤3, Module.finrank K (F06IdealLayer J (δ+j))=3*Nat.choose (n+j-1) j)
    (hann : ∀ x : S ⧸ J, (∀ j, x*Ideal.Quotient.mk J (MvPolynomial.X j)=0) →
      x∈layer (Ideal.Quotient.mkₐ K J) N)
    (htop : Module.finrank K (layer (Ideal.Quotient.mkₐ K J) N)=1) :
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
  let A := layer (Ideal.Quotient.mkₐ K J)
  let top : A N ≃ₗ[K] K :=
    LinearEquiv.ofFinrankEq _ _ (htop.trans (Module.finrank_self K).symm)
  obtain ⟨trace,htr⟩ := top.toLinearMap.exists_extend
  let x : A N := top.symm 1
  have hx : trace (x:S ⧸ J)=1 := by
    change (trace.comp (A N).subtype) x=1
    rw [htr]
    exact top.apply_symm_apply 1
  have hdis (t : Nat) (ht : t<N) : Disjoint (A t) (A N) :=
    h1053ImageLayers_disjoint J hJ (ne_of_lt ht)
  exact h1053ProfileThree_truncatedHilbertSeries J hJ hn N δ hN hδ b
    (fun i => Module.finrank K (A (N-b i))) hb hfree hprofile trace hdis hann htop
    ⟨x,x.property,hx.trans_ne one_ne_zero⟩ (fun i => Module.finBasis K (A (N-b i)))
    (h1053WindowBaseSeries J N) (h1053WindowBaseSeries_coeff J hJ N hann)

#print axioms h1053ProfileThree_truncatedHilbertSeries
#print axioms h1053ProfileThree_manuscript

end PublicationFormalization.H1053
