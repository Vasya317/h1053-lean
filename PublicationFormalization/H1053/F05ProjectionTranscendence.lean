module

public import PublicationFormalization.H1053.ProjectionCounting
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.FiniteType

open scoped BigOperators

namespace PublicationFormalization.H1053

universe u v w

variable {K : Type u} [Field K] {L : Type v} [CommRing L] [IsDomain L] [Algebra K L]
variable {ι : Type w}

/-- Pick actual coordinate indices for a transcendence basis from a
finite list of field generators. Repeated coordinate values do not
inflate the set: only one index is selected for each basis element. -/
private theorem f05SelectTranscendenceCoordinates (x : ι → L) (b : Finset ι)
    [Algebra.IsAlgebraic (Algebra.adjoin K (x '' (↑b : Set ι))) L] :
    ∃ s : Finset ι, s ⊆ b ∧ AlgebraicIndependent K (fun i : s => x i.val) ∧
      s.card = (Algebra.trdeg K L).toNat := by
  classical
  obtain ⟨t, ht, hb⟩ :=
    exists_isTranscendenceBasis_subset (R := K) (x '' (↑b : Set ι))
  have hex (z : t) : ∃ i ∈ b, x i = z.val := ht z.property
  choose f hf hval using hex
  let _ : Fintype t := ((b.finite_toSet.image x).subset ht).fintype
  let s := (Finset.univ : Finset t).image f
  let g (z : t) : s := ⟨f z, Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩⟩
  have hgi : Function.Injective g := by
    intro z z' h
    apply Subtype.ext
    calc
      z.val = x (g z).val := (hval z).symm
      _ = x (g z').val := congrArg (fun i : s => x i.val) h
      _ = z'.val := hval z'
  have hgs : Function.Surjective g := by
    intro i
    obtain ⟨z, _, he⟩ := Finset.mem_image.mp i.property
    exact ⟨z, Subtype.ext he⟩
  let e := Equiv.ofBijective g ⟨hgi, hgs⟩
  refine ⟨s, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hi
    exact hf z
  · have h : IsTranscendenceBasis K
        ((fun z : t => z.val) ∘ e.symm) := IsTranscendenceBasis.comp_equiv e.symm hb
    have heq : ((fun z : t => z.val) ∘ e.symm) = (fun i : s => x i.val) := by
      funext i
      change (e.symm i).val = x i.val
      rw [← hval (e.symm i)]
      exact congrArg (fun j : s => x j.val) (e.apply_symm_apply i)
    rw [heq] at h
    exact h.1
  · have h := congrArg Cardinal.toNat hb.cardinalMk_eq_trdeg
    rw [Cardinal.mk_fintype t, Cardinal.toNat_natCast, Fintype.card_congr e,
      Fintype.card_coe] at h
    exact h

omit [IsDomain L] in
/-- The closed image coordinate algebra contains all surviving selected
coordinates. Their algebraic independence gives a lower bound on its
transcendence degree. -/
private theorem f05SelectedCoordinateCard_le_trdeg (x : ι → L) (s t : Finset ι)
    (hst : s ⊆ t) (hs : AlgebraicIndependent K (fun i : s => x i.val)) :
    s.card ≤ (Algebra.trdeg K (Algebra.adjoin K (x '' (↑t : Set ι)))).toNat := by
  classical
  let R := Algebra.adjoin K (x '' (↑t : Set ι))
  let y (i : s) : R := ⟨x i.val, Algebra.subset_adjoin ⟨i.val, hst i.property, rfl⟩⟩
  have hy : AlgebraicIndependent K y :=
    (R.val.algebraicIndependent_iff Subtype.val_injective).mp hs
  let _ : Algebra.FiniteType K R := Algebra.FiniteType.adjoin_of_finite (t.finite_toSet.image x)
  have hfin : Algebra.trdeg K R < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  have hcard := hy.lift_cardinalMk_le_trdeg
  have h := Cardinal.toNat_le_toNat hcard (Cardinal.lift_lt_aleph0.mpr hfin)
  simpa only [Cardinal.toNat_lift, Cardinal.mk_fintype, Cardinal.toNat_natCast,
    Fintype.card_coe, R] using h

/-- The affine-coordinate part of (173): for a field algebraic over the
coordinates of a component, the weighted sum of the transcendence
degrees of the image algebras is bounded below by the exact expected
multiplicity of every selected independent coordinate. -/
public theorem f05ComponentProjection_trdegLowerBound {n : ℕ}
    (c : Fin n → ℕ) (a : ℕ) (x : (Fin n → ℕ) → L)
    [Algebra.IsAlgebraic (Algebra.adjoin K
      (x '' (↑(boundedMonomialLayer c a) : Set (Fin n → ℕ)))) L] :
    ((∑ i, c i) - a) * (Algebra.trdeg K L).toNat ≤
      ∑ q ∈ properChainProjections c,
        (Algebra.trdeg K (Algebra.adjoin K
          (x '' (↑(boundedMonomialLayer (shortenedCapacity c q) a) : Set (Fin n → ℕ))))).toNat := by
  classical
  obtain ⟨s, hS, hs, hcard⟩ := f05SelectTranscendenceCoordinates (K := K) x (boundedMonomialLayer c a)
  apply shortenedImageDimensionLowerBound c a _ s hS hcard
  intro q _
  let t := boundedMonomialLayer (shortenedCapacity c q) a
  let z (i : ↥(s ∩ t)) : s := ⟨i.val, (Finset.mem_inter.mp i.property).1⟩
  have hz : Function.Injective z := fun _ _ h => Subtype.ext (congrArg (fun i : s => i.val) h)
  have hInd : AlgebraicIndependent K (fun i : ↥(s ∩ t) => x i.val) := hs.comp z hz
  exact f05SelectedCoordinateCard_le_trdeg x (s ∩ t) t Finset.inter_subset_right hInd

/-- The component's dimension bound follows from the corresponding bounds
for all its coordinate images. It uses the full lower bound above, not
an inequality obtained by summing dimensions of fibers. -/
public theorem f05Component_trdeg_le_of_projectionBounds {n : ℕ}
    (c : Fin n → ℕ) (a numerator denominator : ℕ) (x : (Fin n → ℕ) → L)
    [Algebra.IsAlgebraic (Algebra.adjoin K
      (x '' (↑(boundedMonomialLayer c a) : Set (Fin n → ℕ)))) L]
    (ha : a < ∑ i, c i)
    (h : ∀ q ∈ properChainProjections c,
      denominator * (Algebra.trdeg K (Algebra.adjoin K
        (x '' (↑(boundedMonomialLayer (shortenedCapacity c q) a) : Set (Fin n → ℕ))))).toNat ≤
        numerator * (boundedMonomialLayer (shortenedCapacity c q) a).card) :
    denominator * (Algebra.trdeg K L).toNat ≤ numerator * (boundedMonomialLayer c a).card :=
  shortenedLayerDimensionStep c a _ numerator denominator ha _
    (f05ComponentProjection_trdegLowerBound (K := K) c a x) h

/-- The same weighted inequality directly for the algebra generated by
the original finite coordinate list. No generation hypothesis on the
ambient extension is needed. -/
public theorem f05AdjoinedProjection_trdegLowerBound {n : ℕ}
    (c : Fin n → ℕ) (a : ℕ) (x : (Fin n → ℕ) → L) :
    ((∑ i, c i) - a) *
      (Algebra.trdeg K (Algebra.adjoin K (x '' (↑(boundedMonomialLayer c a) : Set _)))).toNat ≤
      ∑ q ∈ properChainProjections c,
        (Algebra.trdeg K (Algebra.adjoin K
          (x '' (↑(boundedMonomialLayer (shortenedCapacity c q) a) : Set _)))).toNat := by
  classical
  let b := boundedMonomialLayer c a
  let R := Algebra.adjoin K (x '' (↑b : Set _))
  let y (i : Fin n → ℕ) : R :=
    if h : i ∈ b then ⟨x i, Algebra.subset_adjoin ⟨i, h, rfl⟩⟩ else 0
  have hy (i : Fin n → ℕ) (h : i ∈ b) : (y i : L) = x i := by simp [y, h]
  have ht : Algebra.adjoin K (y '' (↑b : Set _)) = ⊤ := by
    apply Subalgebra.map_injective (f := R.val) Subtype.val_injective
    rw [AlgHom.map_adjoin, Algebra.map_top, R.range_val, Set.image_image]
    change Algebra.adjoin K ((R.val ∘ y) '' (↑b : Set _)) = Algebra.adjoin K (x '' (↑b : Set _))
    congr 1
    exact Set.image_congr (fun i hi => hy i hi)
  let _ : Algebra.IsAlgebraic (Algebra.adjoin K (y '' (↑b : Set _))) R :=
    ⟨fun v => by
      let z : Algebra.adjoin K (y '' (↑b : Set _)) := ⟨v, by rw [ht]; exact Algebra.mem_top⟩
      exact isAlgebraic_algebraMap z⟩
  obtain ⟨s, hS, hs, hcard⟩ := f05SelectTranscendenceCoordinates (K := K) y b
  have hx : AlgebraicIndependent K (fun i : s => x i.val) := by
    have hm := hs.map' (f := R.val) Subtype.val_injective
    convert hm using 1
    funext i
    exact (hy i.val (hS i.property)).symm
  apply shortenedImageDimensionLowerBound c a _ s hS hcard
  intro q _
  let t := boundedMonomialLayer (shortenedCapacity c q) a
  let z (i : ↥(s ∩ t)) : s := ⟨i.val, (Finset.mem_inter.mp i.property).1⟩
  have hz : Function.Injective z := fun _ _ h => Subtype.ext (congrArg (fun i : s => i.val) h)
  have hInd : AlgebraicIndependent K (fun i : ↥(s ∩ t) => x i.val) := hx.comp z hz
  exact f05SelectedCoordinateCard_le_trdeg x (s ∩ t) t Finset.inter_subset_right hInd

#print axioms f05ComponentProjection_trdegLowerBound
#print axioms f05Component_trdeg_le_of_projectionBounds
#print axioms f05AdjoinedProjection_trdegLowerBound

end PublicationFormalization.H1053
