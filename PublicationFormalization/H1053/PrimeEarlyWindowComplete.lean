module

public import PublicationFormalization.H1053.PrimeEarlyWindow
public import PublicationFormalization.H1053.PrimeEarlyWindowBoundaries

namespace PublicationFormalization.H1053

open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K] {m : Nat}
local notation "Poly" => MvPolynomial (Fin m) K
local notation "layer" => h1053ImageLayer

/-- Forms above the socle may be discarded even in a mixed list with
retained forms: they do not modify the extended ideal. -/
public theorem h1053DiscardAboveSocle {I E : Type*} (J : Ideal Poly)
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) K))
    [FiniteDimensional K (Poly ⧸ J)] (N : Nat)
    (hann : ∀ x : Poly ⧸ J, (∀ j, x*Ideal.Quotient.mk J (MvPolynomial.X j)=0) →
      x∈layer (Ideal.Quotient.mkₐ K J) N)
    (f : I → Poly) (g : E → Poly) (e : E → Nat)
    (he : ∀ i, N<e i) (hg : ∀ i, (g i).IsHomogeneous (e i)) :
    J ⊔ Ideal.span (Set.range (Sum.elim f g)) = J ⊔ Ideal.span (Set.range f) := by
  have high : Ideal.span (Set.range g) ≤ J :=
    sup_eq_left.mp (h1053AdjoinAboveSocle_eq J hJ N hann g e he hg)
  apply le_antisymm
  · refine sup_le le_sup_left (Ideal.span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    cases i with
    | inl i => exact Ideal.mem_sup_right (Ideal.subset_span ⟨i,rfl⟩)
    | inr i => exact Ideal.mem_sup_left (high (Ideal.subset_span ⟨i,rfl⟩))
  · refine sup_le le_sup_left (Ideal.span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨Sum.inl i,rfl⟩)

/-- R-ef110, with an arbitrary finite retained list, including the empty
list. Extra forms above the socle may be arbitrary rather than generic.
The formula is written after discarding those redundant factors. -/
public theorem h1053GeometricallyPrimeWindow_allLists
    {L I E : Type*} [Field L] [Algebra K L] [Infinite K] [Fintype I]
    {G : I → Type*} [∀ i, Fintype (G i)]
    (J P : Ideal Poly) (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) K))
    [FiniteDimensional K (Poly ⧸ J)] (N B : Nat) (hN : 2*B<N)
    (b : I → Nat) (hb : ∀ i, b i≤B) (hPJ : P≤J)
    (hprime : (P.map (MvPolynomial.map (algebraMap K L))).IsPrime)
    (hagree : ∀ d≤B, ∀ f ∈ MvPolynomial.homogeneousSubmodule (Fin m) K d, f∈J → f∈P)
    (trace : (Poly ⧸ J) →ₗ[K] K)
    (hann : ∀ x : Poly ⧸ J, (∀ j, x*Ideal.Quotient.mk J (MvPolynomial.X j)=0) →
      x∈layer (Ideal.Quotient.mkₐ K J) N)
    (hdim : Module.finrank K (layer (Ideal.Quotient.mkₐ K J) N)=1)
    (htrace : ∃ x∈layer (Ideal.Quotient.mkₐ K J) N, trace x≠0)
    (bas : (i : I) → Module.Basis (G i) K (layer (Ideal.Quotient.mkₐ K J) (N-b i)))
    (H : Polynomial ℤ) (hH : ∀ t, H.coeff t=Module.finrank K (F06IdealLayerQuotient J t)) :
    let d := fun i => N-b i
    let Q := H*∏ i : I, (1-Polynomial.X^(d i))
    ∃ C : MvPolynomial (Σ i, G i) K, C≠0 ∧ (∃ z, MvPolynomial.eval z C≠0) ∧
      ∀ z, MvPolynomial.eval z C≠0 →
      ∀ (g : E → Poly) (e : E → Nat), (∀ i, N<e i) →
      (∀ i, (g i).IsHomogeneous (e i)) → ∀ T,
        Module.finrank K (F06IdealLayerQuotient
          (J ⊔ Ideal.span (Set.range
            (Sum.elim (h1053LateFamilyFromCoordinates J d bas z) g))) T) =
          if ∀ j : Fin (T+1), 0<Q.coeff j then (Q.coeff T).toNat else 0 := by
  classical
  dsimp only
  rcases isEmpty_or_nonempty I with hI | hI
  · let : IsEmpty I := hI
    refine ⟨1,one_ne_zero,⟨fun _ => 0,by simp⟩,?_⟩
    intro z _ g e he hg T
    rw [h1053DiscardAboveSocle J hJ N hann _ g e he hg]
    have hrange : Set.range (h1053LateFamilyFromCoordinates J (fun i => N-b i) bas z) =
        (∅ : Set Poly) := by
      ext p
      constructor
      · rintro ⟨i,_⟩
        exact isEmptyElim i
      · simp
    rw [hrange,Ideal.span_empty,sup_bot_eq]
    have ht : Module.finrank K (F06IdealLayerQuotient J N) ≠ 0 := by
      rw [(h1053IdealLayerEquiv J N).finrank_eq,hdim]
      decide
    simpa using h1053BaseHilbert_emptyTruncation J H hH N ht
      (h1053QuotientLayers_zero_above_socle J hJ N hann) T
  · let : Nonempty I := hI
    have hdis : ∀ t<N, Disjoint (layer (Ideal.Quotient.mkₐ K J) t)
        (layer (Ideal.Quotient.mkₐ K J) N) :=
      fun t ht => h1053ImageLayers_disjoint J hJ (ne_of_lt ht)
    obtain ⟨C,hC,hpoint,hopen⟩ := h1053GeometricallyPrimeWindow_truncatedHilbertSeries
      J P hJ N B hN b hb hPJ hprime hagree trace hdis hann hdim htrace bas H hH
    refine ⟨C,hC,hpoint,?_⟩
    intro z hz g e he hg T
    rw [h1053DiscardAboveSocle J hJ N hann _ g e he hg]
    exact hopen z hz T

/-- A high factor cannot change an already truncated series. At its
first possible affected coefficient it subtracts the constant term; if
that term was already nonpositive, truncation had begun at degree zero. -/
public theorem h1053LateFactor_preserves_truncation (Q : Polynomial ℤ) (r d : Nat)
    (hd : 0<d) (hrd : r≤d) (hcut : ∃ j≤r, Q.coeff j≤0) :
    let R := Q*(1-Polynomial.X^d)
    (∃ j≤r, R.coeff j≤0) ∧ ∀ T,
      (if ∀ j : Fin (T+1), 0<R.coeff j then (R.coeff T).toNat else 0) =
      (if ∀ j : Fin (T+1), 0<Q.coeff j then (Q.coeff T).toNat else 0) := by
  let R := Q*(1-Polynomial.X^d)
  change (∃ j≤r, R.coeff j≤0) ∧ _
  have hcoeff (j : Nat) : R.coeff j = Q.coeff j -
      (if d≤j then Q.coeff (j-d) else 0) := by
    simp only [R,mul_sub,mul_one,Polynomial.coeff_sub,Polynomial.coeff_mul_X_pow']
  have hs (j : Nat) (hj : j<d) : R.coeff j=Q.coeff j := by
    rw [hcoeff,ite_eq_right (not_le.mpr hj),sub_zero]
  have hnew : ∃ j≤r, R.coeff j≤0 := by
    by_cases h0 : Q.coeff 0≤0
    · refine ⟨0,Nat.zero_le _,?_⟩
      rwa [hs 0 hd]
    · obtain ⟨j,hj,hc⟩ := hcut
      refine ⟨j,hj,?_⟩
      rcases lt_or_eq_of_le (hj.trans hrd) with hlt | rfl
      · rwa [hs j hlt]
      · rw [hcoeff,ite_eq_left le_rfl,Nat.sub_self]
        omega
  refine ⟨hnew,?_⟩
  intro T
  change (if ∀ j : Fin (T+1), 0<R.coeff j then (R.coeff T).toNat else 0) =
    (if ∀ j : Fin (T+1), 0<Q.coeff j then (Q.coeff T).toNat else 0)
  by_cases hT : T<d
  · have hp : (∀ j : Fin (T+1), 0<R.coeff j) ↔ (∀ j : Fin (T+1), 0<Q.coeff j) := by
      simp_rw [show ∀ j : Fin (T+1), R.coeff (j : Nat)=Q.coeff (j : Nat) from
        fun j => hs j ((Nat.lt_succ_iff.mp j.isLt).trans_lt hT)]
    by_cases hq : ∀ j : Fin (T+1), 0<Q.coeff j
    · rw [ite_eq_left (hp.mpr hq),ite_eq_left hq,hs T hT]
    · rw [ite_eq_right (fun h => hq (hp.mp h)),ite_eq_right hq]
  · have hrt : r≤T := hrd.trans (not_lt.mp hT)
    have hnot (P : Polynomial ℤ) (h : ∃ j≤r, P.coeff j≤0) :
        ¬ (∀ j : Fin (T+1), 0<P.coeff j) := by
      obtain ⟨j,hj,hval⟩ := h
      intro ha
      exact (not_lt.mpr hval) (ha ⟨j,Nat.lt_succ_of_le (hj.trans hrt)⟩)
    rw [ite_eq_right (hnot R hnew),ite_eq_right (hnot Q hcut)]

/-- The prefix argument iterates over any finite list of high factors,
including repeated degrees. -/
public theorem h1053LateFactors_preserve_truncation {E : Type*} [Fintype E]
    (Q : Polynomial ℤ) (r : Nat) (e : E → Nat)
    (he : ∀ i, 0<e i ∧ r≤e i) (hcut : ∃ j≤r, Q.coeff j≤0) :
    let R := Q*∏ i : E, (1-Polynomial.X^(e i))
    ∀ T, (if ∀ j : Fin (T+1), 0<R.coeff j then (R.coeff T).toNat else 0) =
      (if ∀ j : Fin (T+1), 0<Q.coeff j then (Q.coeff T).toNat else 0) := by
  classical
  have step (S : Finset E) :
      let R := Q*∏ i ∈ S, (1-Polynomial.X^(e i))
      (∃ j≤r, R.coeff j≤0) ∧ ∀ T,
        (if ∀ j : Fin (T+1), 0<R.coeff j then (R.coeff T).toNat else 0) =
        (if ∀ j : Fin (T+1), 0<Q.coeff j then (Q.coeff T).toNat else 0) := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty,mul_one]
      exact ⟨hcut,fun _ => trivial⟩
    | @insert a S ha ih =>
      dsimp only at ih ⊢
      rw [Finset.prod_insert ha,show
        Q*((1-Polynomial.X^(e a)) * ∏ i ∈ S, (1-Polynomial.X^(e i))) =
          (Q*∏ i ∈ S, (1-Polynomial.X^(e i)))*(1-Polynomial.X^(e a)) by ac_rfl]
      have hs := h1053LateFactor_preserves_truncation
        (Q*∏ i ∈ S, (1-Polynomial.X^(e i))) r (e a) (he a).1 (he a).2 ih.1
      exact ⟨hs.1, fun T => (hs.2 T).trans (ih.2 T)⟩
  exact (step Finset.univ).2

/-- A layer that is already zero in the base quotient is still zero after
adjoining relations. No homogeneity assumption on the larger ideal is needed
for this statement about the image of a homogeneous layer. -/
public theorem h1053ZeroLayer_of_le (J A : Ideal Poly) (hJA : J≤A) (t : Nat)
    (hz : layer (Ideal.Quotient.mkₐ K J) t = ⊥) :
    Module.finrank K (F06IdealLayerQuotient A t) = 0 := by
  rw [(h1053IdealLayerEquiv A t).finrank_eq]
  have hl : layer (Ideal.Quotient.mkₐ K A) t = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Submodule.mem_map.mp hx
    have hy : Ideal.Quotient.mkₐ K J p ∈ layer (Ideal.Quotient.mkₐ K J) t :=
      Submodule.mem_map.mpr ⟨p,hp,rfl⟩
    rw [hz,Submodule.mem_bot] at hy
    change Ideal.Quotient.mk A p ∈ (⊥ : Submodule K (Poly ⧸ A))
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hJA (Ideal.Quotient.eq_zero_iff_mem.mp hy))]
    exact zero_mem _
  rw [hl,finrank_bot]

/-- The positive truncation in R-ef110 can equivalently retain the formal
factors for any extra homogeneous forms above the socle. -/
public theorem h1053GeometricallyPrimeWindow_withHighFactors
    {L I E : Type*} [Field L] [Algebra K L] [Infinite K] [Fintype I] [Fintype E]
    {G : I → Type*} [∀ i, Fintype (G i)]
    (J P : Ideal Poly) (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) K))
    [FiniteDimensional K (Poly ⧸ J)] (N B : Nat) (hN : 2*B<N)
    (b : I → Nat) (hb : ∀ i, b i≤B) (hPJ : P≤J)
    (hprime : (P.map (MvPolynomial.map (algebraMap K L))).IsPrime)
    (hagree : ∀ d≤B, ∀ f ∈ MvPolynomial.homogeneousSubmodule (Fin m) K d, f∈J → f∈P)
    (trace : (Poly ⧸ J) →ₗ[K] K)
    (hann : ∀ x : Poly ⧸ J, (∀ j, x*Ideal.Quotient.mk J (MvPolynomial.X j)=0) →
      x∈layer (Ideal.Quotient.mkₐ K J) N)
    (hdim : Module.finrank K (layer (Ideal.Quotient.mkₐ K J) N)=1)
    (htrace : ∃ x∈layer (Ideal.Quotient.mkₐ K J) N, trace x≠0)
    (bas : (i : I) → Module.Basis (G i) K (layer (Ideal.Quotient.mkₐ K J) (N-b i)))
    (H : Polynomial ℤ) (hH : ∀ t, H.coeff t=Module.finrank K (F06IdealLayerQuotient J t)) :
    let d := fun i => N-b i
    let Q := H*∏ i : I, (1-Polynomial.X^(d i))
    ∃ C : MvPolynomial (Σ i, G i) K, C≠0 ∧ (∃ z, MvPolynomial.eval z C≠0) ∧
      ∀ z, MvPolynomial.eval z C≠0 →
      ∀ (g : E → Poly) (e : E → Nat), (∀ i, N<e i) →
      (∀ i, (g i).IsHomogeneous (e i)) → ∀ T,
        let R := Q*∏ i : E, (1-Polynomial.X^(e i))
        Module.finrank K (F06IdealLayerQuotient
          (J ⊔ Ideal.span (Set.range
            (Sum.elim (h1053LateFamilyFromCoordinates J d bas z) g))) T) =
          if ∀ j : Fin (T+1), 0<R.coeff j then (R.coeff T).toNat else 0 := by
  classical
  let Q := H*∏ i : I, (1-Polynomial.X^(N-b i))
  obtain ⟨C,hC,hpoint,hopen⟩ := h1053GeometricallyPrimeWindow_allLists (E := E)
    J P hJ N B hN b hb hPJ hprime hagree trace hann hdim htrace bas H hH
  refine ⟨C,hC,hpoint,?_⟩
  intro z hz g e he hg T
  have hv := hopen z hz g e he hg
  have ht := hv (N+1)
  let A := J ⊔ Ideal.span (Set.range
    (Sum.elim (h1053LateFamilyFromCoordinates J (fun i => N-b i) bas z) g))
  have hzTop := h1053ZeroLayer_of_le J A le_sup_left (N+1)
    (h1053QuotientLayers_zero_above_socle J hJ N hann (N+1) (Nat.lt_succ_self N))
  change Module.finrank K (F06IdealLayerQuotient A (N+1)) =
    (if ∀ j : Fin (N+1+1), 0<Q.coeff j then (Q.coeff (N+1)).toNat else 0) at ht
  rw [hzTop] at ht
  have hcut : ∃ j≤N+1, Q.coeff j≤0 := by
    by_contra! hpos
    have hp : ∀ j : Fin (N+1+1), 0<Q.coeff j :=
      fun j => hpos j (Nat.lt_succ_iff.mp j.isLt)
    rw [ite_eq_left hp] at ht
    have htop := hpos (N+1) le_rfl
    omega
  exact (hv T).trans
    (h1053LateFactors_preserve_truncation Q (N+1) e
      (fun i => ⟨(Nat.zero_le N).trans_lt (he i),Nat.succ_le_of_lt (he i)⟩) hcut T).symm

#print axioms h1053DiscardAboveSocle
#print axioms h1053GeometricallyPrimeWindow_allLists
#print axioms h1053LateFactor_preserves_truncation
#print axioms h1053LateFactors_preserve_truncation
#print axioms h1053GeometricallyPrimeWindow_withHighFactors

end PublicationFormalization.H1053
