module

public import PublicationFormalization.H1053.FreeWindowSocle
public import PublicationFormalization.H1053.F06AmbientLower

open scoped BigOperators Matrix

namespace PublicationFormalization.H1053

noncomputable section

variable {K : Type*} [Field K] {m : Nat}

local notation "Poly" => MvPolynomial (Fin m) K
local notation "layer" => h1053ImageLayer

/-- Identify the quotient of the homogeneous polynomial layer by the
ideal's layer with the actual homogeneous image in the quotient ring. -/
@[expose] public def h1053IdealLayerEquiv (J : Ideal Poly) (d : Nat) :
    F06IdealLayerQuotient J d ≃ₗ[K] layer (Ideal.Quotient.mkₐ K J) d := by
  let f := (Ideal.Quotient.mkₐ K J).toLinearMap.comp
    (MvPolynomial.homogeneousSubmodule (Fin m) K d).subtype
  have hker : F06IdealLayer J d = f.ker := by
    ext x
    change x.val ∈ J ↔ Ideal.Quotient.mk J x.val = 0
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  have hrange : f.range = layer (Ideal.Quotient.mkₐ K J) d := by
    dsimp only [f]
    rw [LinearMap.range_comp, Submodule.range_subtype, h1053ImageLayer]
  exact (Submodule.quotEquivOfEq _ _ hker).trans
    (f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange))

public theorem h1053IdealLayerEquiv_mk (J : Ideal Poly) (d : Nat)
    (x : MvPolynomial.homogeneousSubmodule (Fin m) K d) :
    ((h1053IdealLayerEquiv J d ((F06IdealLayer J d).mkQ x)) : Poly ⧸ J) =
      Ideal.Quotient.mk J x.val := by
  unfold h1053IdealLayerEquiv
  simpa only [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearEquiv.coe_ofEq_apply, Submodule.mkQ_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk] using
    LinearMap.quotKerEquivRange_apply_mk
      ((Ideal.Quotient.mkₐ K J).toLinearMap.comp
        (MvPolynomial.homogeneousSubmodule (Fin m) K d).subtype) x

public theorem h1053IdealLayerEquiv_mul (J : Ideal Poly) {L d : Nat} (hd : d ≤ L)
    (g : Poly) (hg : g.IsHomogeneous d) (x : F06IdealLayerQuotient J (L-d)) :
    ((h1053IdealLayerEquiv J L (f06QuotientLayerMul J hd g hg x)) : Poly ⧸ J) =
      (h1053IdealLayerEquiv J (L-d) x : Poly ⧸ J) * Ideal.Quotient.mk J g := by
  obtain ⟨p,rfl⟩ := (F06IdealLayer J (L-d)).mkQ_surjective x
  change ((h1053IdealLayerEquiv J L ((F06IdealLayer J (L-d)).mapQ (F06IdealLayer J L)
    (f06LayerMul hd g hg) _ (Submodule.Quotient.mk p))) : Poly ⧸ J) = _
  rw [Submodule.mapQ_apply]
  simp only [← Submodule.mkQ_apply, h1053IdealLayerEquiv_mk]
  exact (Ideal.Quotient.mk J).map_mul p.val g

variable {I : Type*} [Fintype I]

/-- Every element of the actual adjunction image is a linear combination
of generator products with the chosen bases of the active degrees, and
every such product lies in that image. No maximal-rank hypothesis is used. -/
public theorem h1053AdjunctionMap_range_eq_productSpan
    (J : Ideal Poly) (g : I → Poly) (d : I → Nat) (hg : ∀ i, (g i).IsHomogeneous (d i))
    (L : Nat) {S : {i // d i ≤ L} → Type*} [∀ i, Fintype (S i)]
    (src : (i : {i // d i ≤ L}) → Module.Basis (S i) K (F06IdealLayerQuotient J (L-d i.val))) :
    (f06AdjunctionMap J g d hg L).range =
      Submodule.span K (Set.range (fun it : (Σ i, S i) =>
        f06QuotientLayerMul J it.1.property (g it.1.val) (hg it.1.val) (src it.1 it.2))) := by
  classical
  let A := {i // d i ≤ L}
  let V := fun i : A => F06IdealLayerQuotient J (L-d i.val)
  let M := fun i : A => f06QuotientLayerMul J i.property (g i.val) (hg i.val)
  let F := f06AdjunctionMap J g d hg L
  let P := Submodule.span K (Set.range (fun it : (Σ i, S i) => M it.1 (src it.1 it.2)))
  change F.range = P
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    change LinearMap.lsum K V K M v ∈ P
    rw [LinearMap.lsum_apply, LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro i _
    change M i (v i) ∈ P
    rw [← (src i).sum_repr (v i), map_sum]
    apply Submodule.sum_mem
    intro t _
    rw [map_smul]
    exact P.smul_mem _ (Submodule.subset_span ⟨⟨i,t⟩,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,t⟩,rfl⟩
    refine ⟨Pi.single i (src i t),?_⟩
    change LinearMap.lsum K V K M (Pi.single i (src i t)) = M i (src i t)
    rw [LinearMap.lsum_piSingle]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- For the actual selected late forms, the trace matrix rank subtracts
exactly from the base Hilbert coefficient. This version handles inactive
degrees by restricting the matrix to the active blocks. -/
public theorem h1053HilbertCoeff_add_traceRank
    (J : Ideal Poly) (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin m) K))
    [FiniteDimensional K (Poly ⧸ J)]
    (g : I → Poly) (d : I → Nat) (hg : ∀ i, (g i).IsHomogeneous (d i))
    (N u L : Nat) (huL : L + u = N) (trace : (Poly ⧸ J) →ₗ[K] K)
    (hdis : ∀ t < N, Disjoint (layer (Ideal.Quotient.mkₐ K J) t)
      (layer (Ideal.Quotient.mkₐ K J) N))
    (hann : ∀ x : Poly ⧸ J, (∀ j, x * Ideal.Quotient.mk J (MvPolynomial.X j) = 0) →
      x ∈ layer (Ideal.Quotient.mkₐ K J) N)
    (hdim : Module.finrank K (layer (Ideal.Quotient.mkₐ K J) N) = 1)
    (htrace : ∃ x ∈ layer (Ideal.Quotient.mkₐ K J) N, trace x ≠ 0)
    {R : Type*} [Fintype R] {S G : {i // d i ≤ L} → Type*}
    [∀ i, Fintype (S i)] [∀ i, Fintype (G i)] {q : Nat}
    (e : Fin q ≃ (Σ i, G i)) (dual : Module.Basis R K (layer (Ideal.Quotient.mkₐ K J) u))
    (src : (i : {i // d i ≤ L}) → Module.Basis (S i) K (F06IdealLayerQuotient J (L-d i.val)))
    (forms : (i : {i // d i ≤ L}) → G i → Poly ⧸ J) (z : Fin q → K)
    (hz : ∀ i, (∑ k, z (e.symm ⟨i,k⟩) • forms i k) = Ideal.Quotient.mk J (g i.val)) :
    let liftSrc := fun i t => (h1053IdealLayerEquiv J (L-d i.val) (src i t) : Poly ⧸ J)
    let M := h1053ParameterMatrix (h1053TraceTensor trace e (fun r => (dual r : Poly ⧸ J))
      liftSrc forms) z
    Module.finrank K (F06IdealLayerQuotient (J ⊔ Ideal.span (Set.range g)) L) + M.rank =
      Module.finrank K (F06IdealLayerQuotient J L) := by
  classical
  dsimp only
  let liftSrc := fun i t => (h1053IdealLayerEquiv J (L-d i.val) (src i t) : Poly ⧸ J)
  let F := f06AdjunctionMap J g d hg L
  let E := h1053IdealLayerEquiv J L
  let Q := fun it : (Σ i, S i) =>
    f06QuotientLayerMul J it.1.property (g it.1.val) (hg it.1.val) (src it.1 it.2)
  have hcol (i : {i // d i ≤ L}) (t : S i) :
      (E (Q ⟨i,t⟩) : Poly ⧸ J) = liftSrc i t * (∑ k, z (e.symm ⟨i,k⟩) • forms i k) := by
    rw [hz]
    exact h1053IdealLayerEquiv_mul J i.property (g i.val) (hg i.val) (src i t)
  have hp (i : {i // d i ≤ L}) (t : S i) :
      liftSrc i t * (∑ k, z (e.symm ⟨i,k⟩) • forms i k) ∈ layer (Ideal.Quotient.mkₐ K J) L := by
    rw [← hcol]
    exact (E (Q ⟨i,t⟩)).property
  have hcoords :
      (fun it : (Σ i, S i) =>
        (⟨liftSrc it.1 it.2 * (∑ k, z (e.symm ⟨it.1,k⟩) • forms it.1 k), hp it.1 it.2⟩ :
          layer (Ideal.Quotient.mkₐ K J) L)) = E.toLinearMap ∘ Q := by
    funext it
    exact Subtype.ext (hcol it.1 it.2).symm
  have hr := h1053TraceTensor_rank_eq_productSpan (Ideal.Quotient.mkₐ K J) N u L huL trace
    hdis hann hdim htrace e dual liftSrc forms z hp
  have hf : F.range = Submodule.span K (Set.range Q) :=
    h1053AdjunctionMap_range_eq_productSpan J g d hg L src
  rw [hcoords, Set.range_comp, ← Submodule.map_span, ← hf] at hr
  rw [← (Submodule.equivMapOfInjective E.toLinearMap E.injective F.range).finrank_eq] at hr
  change _ + (h1053ParameterMatrix (h1053TraceTensor trace e _ liftSrc forms) z).rank = _
  rw [hr]
  exact f06AmbientAdjunction_exactDimension J hJ g d hg L

#print axioms h1053IdealLayerEquiv_mul
#print axioms h1053AdjunctionMap_range_eq_productSpan
#print axioms h1053HilbertCoeff_add_traceRank

end

end PublicationFormalization.H1053
