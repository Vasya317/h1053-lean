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

private theorem noActive_dimension (J : Ideal S) (hJ : J.IsHomogeneous H)
    (g : I → S) (d : I → Nat) (hg : ∀ i, (g i).IsHomogeneous (d i)) (L : Nat)
    (hL : ∀ i, L<d i) :
    Module.finrank K (F06IdealLayerQuotient (J ⊔ Ideal.span (Set.range g)) L)=
      Module.finrank K (F06IdealLayerQuotient J L) := by
  classical
  let F := f06AdjunctionMap J g d hg L
  have he : IsEmpty {i // d i≤L} :=
    ⟨fun i => (not_le.mpr (hL i.val)) i.property⟩
  have hF : F=0 := by
    apply LinearMap.ext
    intro x
    have hx : x=0 := funext (fun i => (he.false i).elim)
    rw [hx,map_zero,LinearMap.zero_apply]
  have hd := f06AmbientAdjunction_exactDimension J hJ g d hg L
  change _+Module.finrank K F.range=_ at hd
  rwa [hF,LinearMap.range_zero,finrank_bot,add_zero] at hd

set_option maxHeartbeats 1200000 in
/-- Convert the exact poslayer rank in R-a2140 into the corresponding
coefficient on the original shared parameter space, up to the centre.
Before the first active shift the base quotient is unchanged. -/
public theorem h1053OneRelation_prefixCoefficient [Infinite K]
    (J : Ideal S) (hJ : J.IsHomogeneous H) [FiniteDimensional K (S ⧸ J)]
    (o : MonomialOrder (Fin n)) (f : S) (hn : 3≤n) (N δ r : Nat) (hN : 2*(δ+r)<N)
    (hr : r+2≤δ) (hf : f.IsHomogeneous δ) (hf0 : f≠0)
    (b : I → Nat) (hb : ∀ i, b i≤δ+r) (imax : I) (hmax : b imax=δ+r)
    (hwindow : ∀ d≤δ+r, ∀ x : S, x.IsHomogeneous d → (x∈J ↔ f∣x))
    (trace : (S ⧸ J) →ₗ[K] K)
    (hdis : ∀ d<N, Disjoint (layer (Ideal.Quotient.mkₐ K J) d)
      (layer (Ideal.Quotient.mkₐ K J) N))
    (hann : ∀ x : S ⧸ J, (∀ j, x*Ideal.Quotient.mk J (MvPolynomial.X j)=0) →
      x∈layer (Ideal.Quotient.mkₐ K J) N)
    (hdim : Module.finrank K (layer (Ideal.Quotient.mkₐ K J) N)=1)
    (htrace : ∃ x∈layer (Ideal.Quotient.mkₐ K J) N,trace x≠0)
    (bas : (i : I) → Module.Basis (G i) K (layer (Ideal.Quotient.mkₐ K J) (N-b i)))
    (L : Nat) (hL : L≤N-(δ+r)/2) :
    let d := fun i => N-b i
    let h := fun T => Module.finrank K (F06IdealLayerQuotient J T)
    ∃ P : MvPolynomial (Σ i, G i) K, (∃ z, MvPolynomial.eval z P≠0) ∧
      ∀ z, MvPolynomial.eval z P≠0 →
        Module.finrank K (F06IdealLayerQuotient
          (J ⊔ Ideal.span (Set.range (h1053LateFamilyFromCoordinates J d bas z))) L)=
          h L-∑ i : {i // d i≤L}, h (L-d i.val) := by
  classical
  let B := δ+r
  let d := fun i => N-b i
  let h := fun T => Module.finrank K (F06IdealLayerQuotient J T)
  by_cases hbefore : L<N-B
  · refine ⟨1,⟨fun _ => 0,by simp⟩,?_⟩
    intro z _
    let g := h1053LateFamilyFromCoordinates J d bas z
    have hnone (i : I) : L<d i := by
      have hi := hb i
      dsimp only [d,B] at hbefore ⊢
      omega
    let : IsEmpty {i // d i≤L} := ⟨fun i => (not_le.mpr (hnone i.val)) i.property⟩
    have he := noActive_dimension J hJ g d
      (h1053LateFamilyFromCoordinates_homogeneous J d bas z) L hnone
    simpa using he
  · let Act := {i // d i≤L}
    let u := N-L
    let a (i : Act) := L-d i.val
    let T (i : Act) := Fin (h (a i))
    let R := Fin (Module.finrank K (layer (Ideal.Quotient.mkₐ K J) u))
    let (t : Nat) : Module.Finite K (H t) := (Submodule.fg_iff_finiteDimensional _).mp
      (MvPolynomial.homogeneousSubmodule_fg (Fin n) K t)
    let s (i : Act) : Module.Basis (T i) K (F06IdealLayerQuotient J (a i)) := Module.finBasis K _
    let dual : Module.Basis R K (layer (Ideal.Quotient.mkₐ K J) u) := Module.finBasis K _
    let sl (i : Act) := (s i).map (h1053IdealLayerEquiv J (a i))
    let e : Fin (Fintype.card (Σ i : Act, G i.val)) ≃ (Σ i : Act, G i.val) :=
      (Fintype.equivFin _).symm
    have hLN : L≤N := hL.trans (Nat.sub_le ..)
    have hu0 : B/2≤u := by dsimp only [B,u]; omega
    have hu : u≤B := by dsimp only [B] at hbefore; dsimp only [B,u]; omega
    have ha (i : Act) : u+a i≤B := by
      have hdi := i.property
      have hbi := hb i.val
      dsimp only [d] at hdi
      dsimp only [u,a,d,B]
      omega
    have hamax : ∃ i : Act, a i=B-u := by
      have hi : d imax≤L := by
        dsimp only [d]
        rw [hmax]
        exact le_of_not_gt hbefore
      refine ⟨⟨imax,hi⟩,?_⟩
      dsimp only [a,d,u,B]
      rw [hmax]
      omega
    have heq (i : Act) : N-(u+a i)=d i.val := by
      have hdi := i.property
      dsimp only [u,a]
      omega
    let forms (i : Act) : Module.Basis (G i.val) K
        (layer (Ideal.Quotient.mkₐ K J) (N-(u+a i))) :=
      (bas i.val).map (LinearEquiv.ofEq _ _ (congrArg (layer (Ideal.Quotient.mkₐ K J)) (heq i).symm))
    have hforms (i : Act) (k : G i.val) : (forms i k : S ⧸ J)=bas i.val k := by
      simp only [forms,Module.Basis.map_apply,LinearEquiv.coe_ofEq_apply]
    obtain ⟨p,_,⟨w,hw⟩,hrank⟩ := h1053OneRelation_layerRank J o f hn N δ r u
      (by omega) hr hu0 hu hf hf0 a ha hamax hwindow trace hdis hann hdim htrace e dual sl forms
    let incl : Fin (Fintype.card (Σ i : Act, G i.val)) → (Σ i, G i) :=
      fun k => ⟨(e k).1.val,(e k).2⟩
    have hincl : Function.Injective incl := by
      intro x y hxy
      apply e.injective
      rcases ex : e x with ⟨j,k⟩
      rcases ey : e y with ⟨j',k'⟩
      change (⟨(e x).1.val,(e x).2⟩ : (Σ i, G i))=⟨(e y).1.val,(e y).2⟩ at hxy
      rw [ex,ey] at hxy
      have hj : j=j' := Subtype.ext (congrArg Sigma.fst hxy)
      subst j'
      exact congrArg (Sigma.mk j) (eq_of_heq (Sigma.mk.inj_iff.mp hxy).2)
    refine ⟨MvPolynomial.rename incl p,?_,?_⟩
    · refine ⟨Function.extend incl w (fun _ => 0),?_⟩
      simpa only [MvPolynomial.eval_rename,Function.extend_comp hincl] using hw
    · intro z hz
      have hz' : MvPolynomial.eval (z ∘ incl) p≠0 := by
        simpa only [MvPolynomial.eval_rename] using hz
      have rank := hrank (z ∘ incl) hz'
      let g := h1053LateFamilyFromCoordinates J d bas z
      have hzforms (i : Act) :
          (∑ k, (z ∘ incl) (e.symm ⟨i,k⟩) • (forms i k : S ⧸ J))=
            Ideal.Quotient.mk J (g i.val) := by
        change _=Ideal.Quotient.mk J (h1053LateFamilyFromCoordinates J d bas z i.val)
        rw [h1053LateFamilyFromCoordinates_mk]
        apply Finset.sum_congr rfl
        intro k _
        have hk : incl (e.symm ⟨i,k⟩)=⟨i.val,k⟩ := by
          change (⟨(e (e.symm ⟨i,k⟩)).1.val,(e (e.symm ⟨i,k⟩)).2⟩ : (Σ i, G i))=_
          rw [e.apply_symm_apply]
        simp only [Function.comp_apply,hk,hforms]
      have hcoeff := h1053HilbertCoeff_add_traceRank J hJ g d
        (h1053LateFamilyFromCoordinates_homogeneous J d bas z) N u L (by dsimp only [u]; omega)
        trace hdis hann hdim htrace e dual s (fun i k => (forms i k : S ⧸ J)) (z ∘ incl) hzforms
      simp only [sl,Module.Basis.map_apply] at rank
      dsimp only at hcoeff
      rw [rank,Fintype.card_sigma] at hcoeff
      simp only [T,Fintype.card_fin] at hcoeff
      have heqdim : Module.finrank K (layer (Ideal.Quotient.mkₐ K J) u)=h L := by
        have hdual := h1053GradedTracePair_bijective (Ideal.Quotient.mkₐ K J) N trace hdis
          hann hdim htrace L u (by dsimp only [u]; omega)
        have hx := (LinearEquiv.ofBijective _ hdual).finrank_eq
        rw [Subspace.dual_finrank_eq] at hx
        exact hx.symm.trans (h1053IdealLayerEquiv J L).finrank_eq.symm
      rw [heqdim] at hcoeff
      change Module.finrank K (F06IdealLayerQuotient (J ⊔ Ideal.span (Set.range g)) L) +
        min (h L) (∑ i : Act, h (a i)) = h L at hcoeff
      change Module.finrank K (F06IdealLayerQuotient (J ⊔ Ideal.span (Set.range g)) L)=
        h L-∑ i : Act, h (a i)
      rcases le_total (h L) (∑ i : Act, h (a i)) with hh | hh
      · rw [min_eq_left hh] at hcoeff
        omega
      · rw [min_eq_right hh] at hcoeff
        omega

set_option maxHeartbeats 1800000 in
/-- Complete R-a2140 for every finite list of late shifts. The actual
maximum is used for a nonempty list, with separate free and empty
branches. The assertion does not require a numerical rank hypothesis. -/
public theorem h1053OneRelation_truncatedHilbertSeries [Infinite K]
    (J : Ideal S) (hJ : J.IsHomogeneous H) [FiniteDimensional K (S ⧸ J)]
    (o : MonomialOrder (Fin n)) (f : S) (hn : 3≤n) (N δ r : Nat) (hN : 2*(δ+r)<N)
    (hr : r+2≤δ) (hf : f.IsHomogeneous δ) (hf0 : f≠0)
    (b : I → Nat) (hb : ∀ i, b i≤δ+r)
    (hwindow : ∀ d≤δ+r, ∀ x : S, x.IsHomogeneous d → (x∈J ↔ f∣x))
    (trace : (S ⧸ J) →ₗ[K] K)
    (hdis : ∀ d<N, Disjoint (layer (Ideal.Quotient.mkₐ K J) d)
      (layer (Ideal.Quotient.mkₐ K J) N))
    (hann : ∀ x : S ⧸ J, (∀ j, x*Ideal.Quotient.mk J (MvPolynomial.X j)=0) →
      x∈layer (Ideal.Quotient.mkₐ K J) N)
    (hdim : Module.finrank K (layer (Ideal.Quotient.mkₐ K J) N)=1)
    (htrace : ∃ x∈layer (Ideal.Quotient.mkₐ K J) N,trace x≠0)
    (bas : (i : I) → Module.Basis (G i) K (layer (Ideal.Quotient.mkₐ K J) (N-b i)))
    (P0 : Polynomial ℤ) (hP0 : ∀ t, P0.coeff t=Module.finrank K (F06IdealLayerQuotient J t)) :
    let d := fun i => N-b i
    let Q := P0*∏ i : I, (1-Polynomial.X^(d i))
    ∃ P : MvPolynomial (Σ i, G i) K, P≠0 ∧ (∃ z, MvPolynomial.eval z P≠0) ∧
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
    let B' := Bset.max' ⟨b i₀,hBmem i₀⟩
    have hb' (i : I) : b i≤B' := Finset.le_max' Bset _ (hBmem i)
    obtain ⟨imax,_,himax⟩ := Finset.mem_image.mp
      (show B'∈Bset from Finset.max'_mem _ _)
    have hmax : b imax=B' := himax
    have hBB' : B'≤δ+r := hmax ▸ hb imax
    have hN' : 2*B'<N := by omega
    have hfree (t : Nat) (ht : t<δ) (x : S) (hx : x.IsHomogeneous t) (hxJ : x∈J) : x=0 :=
      h1053OneRelation_freeBelow J f hf hf0 ht (hwindow t (by omega)) x hx hxJ
    by_cases hsmall : B'<δ
    · have hprod : h1053LowProductsSurvive J B' := by
        apply h1053LowProductsSurvive_intro
        intro u v huv x y hx hy hx0 hy0
        apply h1053ImageLayer_mul_ne_zero_of_free (Ideal.Quotient.mkₐ K J) hx hy hx0 hy0
        intro w hw hz
        exact hfree _ (huv.trans_lt hsmall) w hw (Ideal.Quotient.eq_zero_iff_mem.mp hz)
      exact h1053TruncatedHilbertSeries_of_low_products J hJ N B' hN' b hb'
        trace hdis hann hdim htrace hprod bas P0 hP0
    · let r' := B'-δ
      have hr' : r'+2≤δ := by dsimp only [r']; omega
      have hB' : δ+r'=B' := by dsimp only [r']; omega
      have hhN : 2*(δ+r')<N := by rwa [hB']
      have hhb : ∀ i, b i≤δ+r' := by rw [hB']; exact hb'
      have hmax' : b imax=δ+r' := by rwa [hB']
      have hwindow' : ∀ d≤δ+r', ∀ x : S, x.IsHomogeneous d → (x∈J ↔ f∣x) := by
        rw [hB']
        exact fun d hd => hwindow d (hd.trans hBB')
      let C := N-(δ+r')/2
      have hcentre := h1053OneRelation_centralLoad J (by omega) N (δ+r') δ hhN
        (by omega) b imax hmax' hfree trace hdis hann hdim htrace
      exact h1053TruncatedHilbertSeries_of_prefixRankOpens J N (δ+r') C hhN (Nat.sub_le ..)
        b hhb bas P0 hP0 hcentre
        (h1053OneRelation_prefixCoefficient J hJ o f hn N δ r' hhN hr' hf hf0 b hhb imax
          hmax' hwindow' trace hdis hann hdim htrace bas)

/-- Manuscript-facing R-a2140. The trace, the degree bases, and the
Hilbert polynomial are constructed rather than taken as hypotheses.
The only window hypothesis is equality with the homogeneous pieces
of the principal ideal of f. -/
public theorem h1053OneRelation_manuscript [Infinite K]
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
  exact h1053OneRelation_truncatedHilbertSeries J hJ MonomialOrder.lex f hn N δ r hN hr.2 hf hf0
    b hb hwindow trace hdis hann hdim ⟨x,x.property,hx.trans_ne one_ne_zero⟩
    (fun i => Module.finBasis K (A (N-b i))) (h1053WindowBaseSeries J N)
    (h1053WindowBaseSeries_coeff J hJ N hann)

#print axioms h1053OneRelation_prefixCoefficient
#print axioms h1053OneRelation_truncatedHilbertSeries
#print axioms h1053OneRelation_manuscript

end PublicationFormalization.H1053
