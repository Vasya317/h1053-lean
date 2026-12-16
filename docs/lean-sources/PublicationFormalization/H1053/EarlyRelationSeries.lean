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

private theorem earlyRelation_socle_dim (J : Ideal P) [FiniteDimensional K (P ⧸ J)]
    (N L u : Nat) (hLu : L+u=N) (trace : (P ⧸ J) →ₗ[K] K)
    (hdis : ∀ d<N, Disjoint (layer (Ideal.Quotient.mkₐ K J) d)
      (layer (Ideal.Quotient.mkₐ K J) N))
    (hann : ∀ x : P ⧸ J, (∀ j, x*Ideal.Quotient.mk J (MvPolynomial.X j)=0) →
      x∈layer (Ideal.Quotient.mkₐ K J) N)
    (hdim : Module.finrank K (layer (Ideal.Quotient.mkₐ K J) N)=1)
    (htrace : ∃ x∈layer (Ideal.Quotient.mkₐ K J) N, trace x≠0) :
    Module.finrank K (F06IdealLayerQuotient J L)=Module.finrank K (layer (Ideal.Quotient.mkₐ K J) u) := by
  have hdual := h1053GradedTracePair_bijective (Ideal.Quotient.mkₐ K J) N trace hdis
    hann hdim htrace L u hLu
  have he := (LinearEquiv.ofBijective _ hdual).finrank_eq
  rw [Subspace.dual_finrank_eq] at he
  exact (h1053IdealLayerEquiv J L).finrank_eq.trans he

set_option maxHeartbeats 1600000 in
/-- Each coefficient, up to and including the centre, on the original
space of all selected late forms. Inactive degrees are allowed to have
no source summands. The proof uses exactly the two numerical tests. -/
public theorem h1053EarlyRelation_prefixCoefficient [Infinite K]
    (J : Ideal P) (hJ : J.IsHomogeneous H) [FiniteDimensional K (P ⧸ J)]
    (j : Fin n) (N B : Nat) (hN : 2*B<N) (b : I → Nat) (hb : ∀ i, b i≤B)
    (imax : I) (hmax : b imax=B)
    (hupper : ∀ u, B/2<u → u≤B →
      (∑ i : {i // u≤b i}, Module.finrank K (F06IdealLayerQuotient J (b i.val-u)))≤
        Module.finrank K (F06IdealLayerQuotient J u)-Module.finrank K (F06IdealLayer J B))
    (hcentre : Module.finrank K (F06IdealLayerQuotient J (B/2))≤
      Nat.choose (n+(B-B/2)-1) (B-B/2)-Module.finrank K (F06IdealLayer J B))
    (trace : (P ⧸ J) →ₗ[K] K)
    (hdis : ∀ d<N, Disjoint (layer (Ideal.Quotient.mkₐ K J) d)
      (layer (Ideal.Quotient.mkₐ K J) N))
    (hann : ∀ x : P ⧸ J, (∀ j, x*Ideal.Quotient.mk J (MvPolynomial.X j)=0) →
      x∈layer (Ideal.Quotient.mkₐ K J) N)
    (hdim : Module.finrank K (layer (Ideal.Quotient.mkₐ K J) N)=1)
    (htrace : ∃ x∈layer (Ideal.Quotient.mkₐ K J) N, trace x≠0)
    (bas : (i : I) → Module.Basis (G i) K (layer (Ideal.Quotient.mkₐ K J) (N-b i)))
    (L : Nat) (hL : L≤N-B/2) :
    let d := fun i => N-b i
    let h := fun T => Module.finrank K (F06IdealLayerQuotient J T)
    ∃ Q : MvPolynomial (Σ i, G i) K, (∃ z, MvPolynomial.eval z Q≠0) ∧
      ∀ z, MvPolynomial.eval z Q≠0 →
        Module.finrank K (F06IdealLayerQuotient
          (J ⊔ Ideal.span (Set.range (h1053LateFamilyFromCoordinates J d bas z))) L)=
          h L-∑ i : {i // d i≤L}, h (L-d i.val) := by
  classical
  let d := fun i => N-b i
  let h := fun T => Module.finrank K (F06IdealLayerQuotient J T)
  let π := Ideal.Quotient.mkₐ K J
  let Act := {i // d i≤L}
  by_cases hbefore : L<N-B
  · have hnone : IsEmpty Act := ⟨fun i => by
      have hi := i.property
      have hbi := hb i.val
      dsimp only [d] at hi
      omega⟩
    let : IsEmpty Act := hnone
    refine ⟨1,⟨fun _ => 0,by simp⟩,?_⟩
    intro z _
    let g := h1053LateFamilyFromCoordinates J d bas z
    let hg := h1053LateFamilyFromCoordinates_homogeneous J d bas z
    have hs : f06AdjunctionMap J g d hg L=0 := by
      apply LinearMap.ext
      intro x
      have hx : x=0 := funext (fun i => (hnone.false i).elim)
      rw [hx,map_zero,LinearMap.zero_apply]
    have he := f06AmbientAdjunction_exactDimension J hJ g d hg L
    rw [hs,LinearMap.range_zero,finrank_bot,add_zero] at he
    change _=h L-∑ i : Act, h (L-d i.val)
    simpa only [Finset.sum_of_isEmpty,Nat.sub_zero] using he
  · let u := N-L
    let a (i : Act) := L-d i.val
    let T (i : Act) := Fin (h (a i))
    let R := Fin (Module.finrank K (layer π u))
    let (t : Nat) : Module.Finite K (H t) := Module.Finite.iff_fg.mpr
      (MvPolynomial.homogeneousSubmodule_fg (Fin n) K t)
    let src (i : Act) : Module.Basis (T i) K (F06IdealLayerQuotient J (a i)) := Module.finBasis K _
    let dual : Module.Basis R K (layer π u) := Module.finBasis K _
    let sl (i : Act) := (src i).map (h1053IdealLayerEquiv J (a i))
    let e : Fin (Fintype.card (Σ i : Act, G i.val)) ≃ (Σ i : Act, G i.val) :=
      (Fintype.equivFin _).symm
    have hLN : L≤N := hL.trans (Nat.sub_le ..)
    have hu : u≤B := by dsimp only [u]; omega
    have huc : B/2≤u := by dsimp only [u]; omega
    have hua (i : Act) : u+a i=b i.val := by
      have hdi := i.property
      have hbi := hb i.val
      dsimp only [d] at hdi
      dsimp only [u,a,d]
      omega
    have ha (i : Act) : u+a i≤B := (hua i).trans_le (hb i.val)
    have heq (i : Act) : N-(u+a i)=d i.val := by simp only [hua,d]
    let forms (i : Act) : Module.Basis (G i.val) K (layer π (N-(u+a i))) :=
      (bas i.val).map (LinearEquiv.ofEq _ _ (congrArg (layer π) (heq i).symm))
    have hf (i : Act) (k : G i.val) : (forms i k : P ⧸ J)=bas i.val k := by
      simp only [forms,Module.Basis.map_apply,LinearEquiv.coe_ofEq_apply]
    have hsep (i : Act) (y : P ⧸ J) (hy : y∈layer π (u+a i)) (hy₀ : y≠0) :
        ∃ k : G i.val, trace (y*(forms i k : P ⧸ J))≠0 := by
      obtain ⟨z,hz,hz₀⟩ := h1053Socle_separates π N trace hdis hann hdim htrace
        (u+a i) (N-(u+a i)) (by have := ha i; omega) y hy hy₀
      by_contra! hc
      apply hz₀
      have hs := congrArg (fun q : layer π (N-(u+a i)) => (q : P ⧸ J))
        ((forms i).sum_repr ⟨z,hz⟩)
      simp only [Submodule.coe_sum,Submodule.coe_smul] at hs
      rw [←hs,Finset.mul_sum,map_sum]
      simp [map_smul,hc]
    have hdimU : Fintype.card R=h u := by
      change Fintype.card (Fin (Module.finrank K (layer π u)))=_
      rw [Fintype.card_fin]
      exact (h1053IdealLayerEquiv J u).finrank_eq.symm
    have hdom : Fintype.card (Σ i, T i)=∑ i : Act, h (a i) := by
      rw [Fintype.card_sigma]
      simp only [T,Fintype.card_fin]
    have hm :
        Fintype.card (Σ i, T i)≤Nat.choose (n+u-1) u-Module.finrank K (F06IdealLayer J B) ∨
        ∃ i : Act, Fintype.card R≤
          Nat.choose (n+a i-1) (a i)-Module.finrank K (F06IdealLayer J B) := by
      by_cases hc : u=B/2
      · right
        have imaxActive : d imax≤L := by
          dsimp only [d]
          rw [hmax]
          exact le_of_not_gt hbefore
        let k : Act := ⟨imax,imaxActive⟩
        have hk := hua k
        change u+a k=b imax at hk
        rw [hmax] at hk
        have ha' : a k=B-B/2 := by omega
        exact ⟨k,by rw [hdimU,ha',hc]; exact hcentre⟩
      · left
        rw [hdom]
        let E : Act ≃ {i // u≤b i} :=
          Equiv.subtypeEquivRight (fun i => by
            have hbi := hb i
            dsimp only [d,u]
            omega)
        have he (i : Act) : a i=b (E i).val-u := by
          have hh := hua i
          change a i=b i.val-u
          omega
        have hsum : (∑ i : Act, h (a i))=∑ i : {i // u≤b i}, h (b i.val-u) := by
          calc
            _ = ∑ i : Act, h (b (E i).val-u) :=
              Finset.sum_congr rfl (fun i _ => congrArg h (he i))
            _ = _ := Equiv.sum_comp E (fun i : {i // u≤b i} => h (b i.val-u))
        rw [hsum]
        refine (hupper u (by omega) hu).trans (Nat.sub_le_sub_right ?_ _)
        have hd := h1053EarlyRelation_layer_add J u
        change h u+Module.finrank K (F06IdealLayer J u)=_ at hd
        change h u≤_
        omega
    obtain ⟨Q,_,⟨w,hw⟩,hrank⟩ :=
      h1053EarlyRelation_actualLayer_open J j u B a ha trace e dual sl
        (fun i k => (forms i k : P ⧸ J)) hsep hm
    let incl : Fin (Fintype.card (Σ i : Act, G i.val)) → (Σ i, G i) :=
      fun k => ⟨(e k).1.val,(e k).2⟩
    have hincl : Function.Injective incl := by
      intro x y hxy
      apply e.injective
      rcases ex : e x with ⟨k,t⟩
      rcases ey : e y with ⟨k',t'⟩
      change (⟨(e x).1.val,(e x).2⟩ : (Σ i, G i))=⟨(e y).1.val,(e y).2⟩ at hxy
      rw [ex,ey] at hxy
      have hk : k=k' := Subtype.ext (congrArg Sigma.fst hxy)
      subst k'
      exact congrArg (Sigma.mk k) (eq_of_heq (Sigma.mk.inj_iff.mp hxy).2)
    refine ⟨MvPolynomial.rename incl Q,?_,?_⟩
    · refine ⟨Function.extend incl w (fun _ => 0),?_⟩
      simpa only [MvPolynomial.eval_rename,Function.extend_comp hincl] using hw
    · intro z hz
      have hz' : MvPolynomial.eval (z ∘ incl) Q≠0 := by
        simpa only [MvPolynomial.eval_rename] using hz
      have rank := hrank (z ∘ incl) hz'
      let g := h1053LateFamilyFromCoordinates J d bas z
      have hzforms (i : Act) :
          (∑ k, (z ∘ incl) (e.symm ⟨i,k⟩) • (forms i k : P ⧸ J))=
            Ideal.Quotient.mk J (g i.val) := by
        change _=Ideal.Quotient.mk J (h1053LateFamilyFromCoordinates J d bas z i.val)
        rw [h1053LateFamilyFromCoordinates_mk]
        apply Finset.sum_congr rfl
        intro k _
        have hk : incl (e.symm ⟨i,k⟩)=⟨i.val,k⟩ := by
          change (⟨(e (e.symm ⟨i,k⟩)).1.val,(e (e.symm ⟨i,k⟩)).2⟩ : (Σ i, G i))=_
          rw [e.apply_symm_apply]
        simp only [Function.comp_apply,hk,hf]
      have huL : L+u=N := Nat.add_sub_of_le hLN
      have hc := h1053HilbertCoeff_add_traceRank J hJ g d
        (h1053LateFamilyFromCoordinates_homogeneous J d bas z) N u L huL
        trace hdis hann hdim htrace e dual src (fun i k => (forms i k : P ⧸ J)) (z ∘ incl) hzforms
      simp only [sl,Module.Basis.map_apply] at rank
      dsimp only at hc
      rw [rank,hdom,hdimU] at hc
      have hd : h L=h u := (earlyRelation_socle_dim J N L u huL
        trace hdis hann hdim htrace).trans (h1053IdealLayerEquiv J u).finrank_eq.symm
      change Module.finrank K (F06IdealLayerQuotient (J ⊔ Ideal.span (Set.range g)) L) +
        min (h u) (∑ i : Act, h (a i))=h L at hc
      change Module.finrank K (F06IdealLayerQuotient (J ⊔ Ideal.span (Set.range g)) L)=
        h L-∑ i : Act, h (a i)
      rw [←hd] at hc
      rcases le_total (h L) (∑ i : Act, h (a i)) with hle | hle
      · rw [min_eq_left hle] at hc
        omega
      · rw [min_eq_right hle] at hc
        omega

set_option maxHeartbeats 1600000 in
/-- R-79dd4 as stated for the fixed characteristic-zero quotient. The
two dimension margins are stated by addition, so a negative integer
difference in the manuscript is not silently replaced by zero. A
maximal shift is required, and all coefficients use one common open. -/
public theorem h1053EarlyRelation_manuscript [CharZero K]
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
  classical
  let A := layer (Ideal.Quotient.mkₐ K J)
  let H₀ := h1053WindowBaseSeries J N
  let h := fun t => Module.finrank K (F06IdealLayerQuotient J t)
  let u := B/2
  let a := B-u
  let C := N-u
  let top : A N ≃ₗ[K] K :=
    LinearEquiv.ofFinrankEq _ _ (hdim.trans (Module.finrank_self K).symm)
  obtain ⟨trace,htr⟩ := top.toLinearMap.exists_extend
  let x : A N := top.symm 1
  have hx : trace (x:P ⧸ J)=1 := by
    change (trace.comp (A N).subtype) x=1
    rw [htr]
    exact top.apply_symm_apply 1
  have htrace : ∃ x∈A N, trace x≠0 := ⟨x,x.property,hx.trans_ne one_ne_zero⟩
  have hdis (t : Nat) (ht : t<N) : Disjoint (A t) (A N) :=
    h1053ImageLayers_disjoint J hJ (ne_of_lt ht)
  have hH : ∀ t, H₀.coeff t=(h t:ℤ) := h1053WindowBaseSeries_coeff J hJ N hann
  have htop : h N=1 := (h1053IdealLayerEquiv J N).finrank_eq.trans hdim
  have hpositive (t : Nat) (ht : t≤N) : 0<h t := by
    by_contra! hc
    have hzero := f06PolynomialQuotientZeroAbove J ht (Nat.eq_zero_of_le_zero hc)
    exact Nat.zero_ne_one (hzero.symm.trans htop)
  have hCu : h C=h u :=
    (earlyRelation_socle_dim J N C u (by dsimp only [C,u]; omega)
      trace hdis hann hdim htrace).trans (h1053IdealLayerEquiv J u).finrank_eq.symm
  have hUa : h u≤h a := by
    have h1 := h1053EarlyRelation_idealLayer_le J j (show a≤B from Nat.sub_le _ _)
    have h2 := h1053EarlyRelation_layer_add J a
    change h a+Module.finrank K (F06IdealLayer J a)=_ at h2
    change h u+Module.finrank K (F06IdealLayer J B)≤Nat.choose (n+a-1) a at hcentre
    omega
  have hload : h C≤∑ i : {i // N-b i≤C}, h (C-(N-b i.val)) := by
    let k : {i // N-b i≤C} := ⟨imax,by rw [hmax]; dsimp only [C,u]; omega⟩
    have hs := Finset.single_le_sum (f:=fun i : {i // N-b i≤C} => h (C-(N-b i.val)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    have hka : C-(N-b k.val)=a := by
      change C-(N-b imax)=a
      rw [hmax]
      dsimp only [C,u,a]
      omega
    rw [hka] at hs
    exact hCu.le.trans (hUa.trans hs)
  let bas := fun i => Module.finBasis K (A (N-b i))
  have hupp' (t : Nat) (ht : B/2<t) (hB : t≤B) :
      (∑ i : {i // t≤b i}, h (b i.val-t))≤h t-Module.finrank K (F06IdealLayer J B) := by
    have he := hupper t ht hB
    change (∑ i : {i // t≤b i}, h (b i.val-t))+
      Module.finrank K (F06IdealLayer J B)≤h t at he
    omega
  have hc' : h u≤Nat.choose (n+a-1) a-Module.finrank K (F06IdealLayer J B) := by
    change h u+Module.finrank K (F06IdealLayer J B)≤Nat.choose (n+a-1) a at hcentre
    omega
  obtain ⟨Q,hQ,hex,hforce⟩ := h1053TruncatedHilbertSeries_of_prefixRankOpens J N B C hN
    (Nat.sub_le ..) b hb bas H₀ hH hload
    (fun L hL => h1053EarlyRelation_prefixCoefficient J hJ j N B hN b hb imax hmax hupp' hc'
      trace hdis hann hdim htrace bas L hL)
  refine ⟨Q,hQ,hex,?_⟩
  intro z hz T
  exact (hforce z hz T).trans (f06PositiveTruncation_product_eq_sum Finset.univ
    h H₀ b hN (fun i _ => hb i) hH htop hpositive T)

#print axioms h1053EarlyRelation_prefixCoefficient
#print axioms h1053EarlyRelation_manuscript

end PublicationFormalization.H1053
