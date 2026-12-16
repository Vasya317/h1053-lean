module

public import PublicationFormalization.H1053.ProfileAlphaPrefix
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace PublicationFormalization.H1053

open scoped BigOperators

variable {K : Type} [Field K] {n : Nat}
variable {I : Type} [Fintype I]
local notation "S" => MvPolynomial (Fin n) K
local notation "H" => MvPolynomial.homogeneousSubmodule (Fin n) K
local notation "layer" => h1053ImageLayer
attribute [local instance] MvPolynomial.gradedAlgebra

set_option maxHeartbeats 1800000 in
/-- Q-alpha: the complete positive-truncated Hilbert series of a generic
finite late family for the three-generator numerical low ideal profile.
The same nonempty polynomial open works in all degrees simultaneously. -/
public theorem h1053ProfileAlpha_truncatedHilbertSeries [Infinite K]
    (J : Ideal S) (hJ : J.IsHomogeneous H) [FiniteDimensional K (S ⧸ J)]
    (hn : 16≤n) (N δ : Nat) (hN : 2*(δ+2)<N) (hδ : 4≤δ)
    (b m : I → Nat) (hb : ∀ i, b i≤δ+2)
    (hfree : ∀ t<δ, F06IdealLayer J t=⊥)
    (hprofile : ∀ j≤2, Module.finrank K (F06IdealLayer J (δ+j))=3*Nat.choose (n+j-1) j)
    (trace : (S ⧸ J) →ₗ[K] K)
    (hdis : ∀ d<N, Disjoint (layer (Ideal.Quotient.mkₐ K J) d)
      (layer (Ideal.Quotient.mkₐ K J) N))
    (hann : ∀ x : S ⧸ J, (∀ j, x*Ideal.Quotient.mk J (MvPolynomial.X j)=0) →
      x∈layer (Ideal.Quotient.mkₐ K J) N)
    (hdim : Module.finrank K (layer (Ideal.Quotient.mkₐ K J) N)=1)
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
  rcases isEmpty_or_nonempty I with hI | hI
  · let : IsEmpty I := hI
    refine ⟨1,one_ne_zero,⟨fun _ => 0,by simp⟩,?_⟩
    intro z _ T
    have he : Set.range (h1053LateFamilyFromCoordinates J (fun i => N-b i) bas z)=
        (∅ : Set S) := by
      ext p
      constructor
      · rintro ⟨i,_⟩
        exact isEmptyElim i
      · simp
    have hN0 : Module.finrank K (F06IdealLayerQuotient J N)≠0 := by
      rw [(h1053IdealLayerEquiv J N).finrank_eq,hdim]
      decide
    change Module.finrank K (F06IdealLayerQuotient
      (J ⊔ Ideal.span (Set.range (h1053LateFamilyFromCoordinates J (fun i => N-b i) bas z))) T)=_
    rw [he,Ideal.span_empty,sup_bot_eq]
    simpa only [Fintype.prod_empty,mul_one] using
      h1053BaseHilbert_emptyTruncation J P0 hP0 N hN0
        (h1053QuotientLayers_zero_above_socle J hJ N hann) T
  · let : Nonempty I := hI
    obtain ⟨i₀⟩ := hI
    let Bset := Finset.univ.image b
    have hBmem (i : I) : b i∈Bset := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    let B := Bset.max' ⟨b i₀,hBmem i₀⟩
    have hb' (i : I) : b i≤B := Finset.le_max' Bset _ (hBmem i)
    obtain ⟨imax,_,himax⟩ := Finset.mem_image.mp
      (show B∈Bset from Finset.max'_mem _ _)
    have hmax : b imax=B := himax
    have hcap : B≤δ+2 := hmax ▸ hb imax
    have hN' : 2*B<N := by omega
    have hfree' (t : Nat) (ht : t<δ) (x : S) (hx : x.IsHomogeneous t) (hxJ : x∈J) : x=0 := by
      let v : H t := ⟨x,hx⟩
      have hv : v∈F06IdealLayer J t := hxJ
      rw [hfree t ht,Submodule.mem_bot] at hv
      exact congrArg Subtype.val hv
    by_cases hsmall : B<δ
    · have hprod : h1053LowProductsSurvive J B := by
        apply h1053LowProductsSurvive_intro
        intro u v huv x y hx hy hx0 hy0
        apply h1053ImageLayer_mul_ne_zero_of_free (Ideal.Quotient.mkₐ K J) hx hy hx0 hy0
        intro w hw hz
        exact hfree' _ (huv.trans_lt hsmall) w hw (Ideal.Quotient.eq_zero_iff_mem.mp hz)
      exact h1053TruncatedHilbertSeries_of_low_products J hJ N B hN' b hb'
        trace hdis hann hdim htrace hprod bas P0 hP0
    · let s := B-δ
      have hs : s≤2 := by dsimp only [s]; omega
      have he : δ+s=B := by dsimp only [s]; omega
      have hhN : 2*(δ+s)<N := by rwa [he]
      have hhb : ∀ i, b i≤δ+s := by rw [he]; exact hb'
      have hmax' : b imax=δ+s := by rwa [he]
      let C := N-(δ+s)/2
      have hcentre := h1053OneRelation_centralLoad J (by omega) N (δ+s) δ hhN
        (by omega) b imax hmax' hfree' trace hdis hann hdim htrace
      exact h1053TruncatedHilbertSeries_of_prefixRankOpens J N (δ+s) C hhN (Nat.sub_le ..)
        b hhb bas P0 hP0 hcentre
        (h1053ProfileAlpha_prefixCoefficient J hJ hn N δ s hhN hδ hs b m hhb imax
          hmax' hfree hprofile trace hdis hann hdim htrace bas)

/-- Manuscript-facing Q-alpha with the trace and the late degree bases
constructed from the socle hypotheses. -/
public theorem h1053ProfileAlpha_manuscript [Infinite K]
    (J : Ideal S) (hJ : J.IsHomogeneous H) [FiniteDimensional K (S ⧸ J)]
    (hn : 16≤n) (N δ : Nat) (hN : 2*(δ+2)<N) (hδ : 4≤δ)
    (b : I → Nat) (hb : ∀ i, b i≤δ+2)
    (hfree : ∀ t<δ, F06IdealLayer J t=⊥)
    (hprofile : ∀ j≤2, Module.finrank K (F06IdealLayer J (δ+j))=3*Nat.choose (n+j-1) j)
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
  let A := layer (Ideal.Quotient.mkₐ K J)
  let top : A N ≃ₗ[K] K :=
    LinearEquiv.ofFinrankEq _ _ (hdim.trans (Module.finrank_self K).symm)
  obtain ⟨trace,htr⟩ := top.toLinearMap.exists_extend
  let x : A N := top.symm 1
  have hx : trace (x:S ⧸ J)=1 := by
    change (trace.comp (A N).subtype) x=1
    rw [htr]
    exact top.apply_symm_apply 1
  have hdis (t : Nat) (ht : t<N) : Disjoint (A t) (A N) :=
    h1053ImageLayers_disjoint J hJ (ne_of_lt ht)
  exact h1053ProfileAlpha_truncatedHilbertSeries J hJ hn N δ hN hδ b
    (fun i => Module.finrank K (A (N-b i))) hb hfree hprofile trace hdis hann hdim
    ⟨x,x.property,hx.trans_ne one_ne_zero⟩ (fun i => Module.finBasis K (A (N-b i)))
    (h1053WindowBaseSeries J N) (h1053WindowBaseSeries_coeff J hJ N hann)

#print axioms h1053ProfileAlpha_truncatedHilbertSeries
#print axioms h1053ProfileAlpha_manuscript

end PublicationFormalization.H1053
