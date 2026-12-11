module

public import PublicationFormalization.H1053.F05RankEnvelopeIncidence
public import PublicationFormalization.H1053.F05MixedTransportCoordinates
import Lean.Elab.Tactic.Omega

namespace PublicationFormalization.H1053

open scoped BigOperators

variable {m n : Nat}

public theorem f05MapExponent_weight (e : Fin m ↪ Fin n) (v : F06Exponent m) :
    f06Weight (v.mapDomain e)=f06Weight v := by
  classical
  unfold f06Weight
  calc
    _ = ∑ j ∈ Finset.univ.map e, (v.mapDomain e) j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))
      intro j _ hj
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨i,rfl⟩
      exact hj (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    _ = _ := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun i _ => Finsupp.mapDomain_apply_of_injective e.injective v i

public theorem f05MapExponent_injective (e : Fin m ↪ Fin n) :
    Function.Injective (Finsupp.mapDomain (M := Nat) e) := by
  intro v w h
  ext j
  have hh := congrArg (fun x : F06Exponent n => x (e j)) h
  simpa only [Finsupp.mapDomain_apply_of_injective e.injective] using hh

/-- Rename retained variables and insert zero coordinates. This is an
equivalence of actual exponent layers, not just an equality of counts. -/
public noncomputable def f05CapBoxLayerEquiv (e : Fin m ↪ Fin n)
    (small : F06Exponent m) (big : F06Exponent n) (hcap : ∀ j, big (e j)=small j)
    (hzero : ∀ j ∉ Set.range e, big j=0) (d : Nat) :
    F06LayerIndex small d ≃ F06LayerIndex big d := by
  let lift (v : F06LayerIndex small d) : F06LayerIndex big d := by
    have hv := (f06MemSupport _ _ _).mp v.property
    refine ⟨v.val.mapDomain e,(f06MemSupport _ _ _).mpr ⟨?_,(f05MapExponent_weight e _).trans hv.2⟩⟩
    intro j
    by_cases h : j∈Set.range e
    · obtain ⟨i,rfl⟩ := h
      rw [Finsupp.mapDomain_apply_of_injective e.injective,hcap]
      exact hv.1 i
    · rw [Finsupp.mapDomain_of_notMem_range _ _ h]
      exact Nat.zero_le _
  refine Equiv.ofBijective lift ⟨?_,?_⟩
  · intro v w h
    exact Subtype.ext (f05MapExponent_injective e (congrArg Subtype.val h))
  · intro w
    have hw := (f06MemSupport _ _ _).mp w.property
    let v : F06Exponent m := Finsupp.equivFunOnFinite.symm fun i => w.val (e i)
    have he : v.mapDomain e=w.val := by
      ext j
      by_cases h : j∈Set.range e
      · obtain ⟨i,rfl⟩ := h
        rw [Finsupp.mapDomain_apply_of_injective e.injective]
        exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun k => w.val (e k))) i
      · rw [Finsupp.mapDomain_of_notMem_range _ _ h]
        exact (Nat.eq_zero_of_le_zero (by simpa only [hzero j h] using hw.1 j)).symm
    have hdeg : f06Weight v=d := by rw [←f05MapExponent_weight e v,he,hw.2]
    have hle : v≤small := by
      intro i
      exact (hcap i) ▸ hw.1 (e i)
    exact ⟨⟨v,(f06MemSupport _ _ _).mpr ⟨hle,hdeg⟩⟩,Subtype.ext he⟩

@[simp] public theorem f05CapBoxLayerEquiv_apply_val (e : Fin m ↪ Fin n)
    (small : F06Exponent m) (big : F06Exponent n) (hcap : ∀ j, big (e j)=small j)
    (hzero : ∀ j ∉ Set.range e, big j=0) (d : Nat) (v : F06LayerIndex small d) :
    (f05CapBoxLayerEquiv e small big hcap hzero d v).val=v.val.mapDomain e := by
  unfold f05CapBoxLayerEquiv
  rfl

/-- The relabelled coefficient vector gives the same matrix up to row
and column equivalences. In particular this preserves multiplication rank. -/
public theorem f05CapBoxProductMatrix_rank {L : Type*} [Field L] (e : Fin m ↪ Fin n)
    (small : F06Exponent m) (big : F06Exponent n) (hcap : ∀ j, big (e j)=small j)
    (hzero : ∀ j ∉ Set.range e, big j=0) (a b c : Nat) (w : F06LayerIndex big a → L) :
    let E := f05CapBoxLayerEquiv e small big hcap hzero
    (f06LayerProductMatrix small b c (f06LayerRepresentative small a (w ∘ E a))).rank =
      (f06LayerProductMatrix big b c (f06LayerRepresentative big a w)).rank := by
  classical
  dsimp only
  let E := f05CapBoxLayerEquiv e small big hcap hzero
  let M := f06LayerProductMatrix big b c (f06LayerRepresentative big a w)
  have hM : M.submatrix (E c) (E b) =
      f06LayerProductMatrix small b c (f06LayerRepresentative small a (w ∘ E a)) := by
    ext t j
    dsimp only [M,Matrix.submatrix_apply]
    rw [←f05EnvelopeMatrix_capped (K := L),←f05EnvelopeMatrix_capped (K := L)]
    unfold f05EnvelopeMatrix
    apply (Fintype.sum_equiv (E a) _ _ ?_).symm
    intro i
    have he : (E a i).val+(E b j).val=(E c t).val ↔ i.val+j.val=t.val := by
      change ((f05CapBoxLayerEquiv e small big hcap hzero a i).val+ _ = _) ↔ _
      simp only [E,f05CapBoxLayerEquiv_apply_val,←Finsupp.mapDomain_add,
        (f05MapExponent_injective e).eq_iff]
    simp only [Function.comp_apply,he]
  rw [←hM,Matrix.rank_submatrix]

/-- Every box of capacity at most two is the mixed box on its nonzero
coordinates. Retain the embedding for transporting the actual layers. -/
public theorem f05MixedCap_realizes_counts {n : Nat} (A : F06Exponent n) (hA : ∀ j, A j≤2) :
    let p := (Finset.univ.filter fun i => A i=2).card
    let s := (Finset.univ.filter fun i => A i=1).card
    ∃ e : Fin (p+s) ↪ Fin n,
      (∀ j, A (e j)=f05MixedCap p s j) ∧
      (∀ j ∉ Set.range e, A j=0) ∧ f06Weight A=2*p+s := by
  classical
  let C := {j : Fin n // A j=2}
  let S := {j : Fin n // A j=1}
  let p := Fintype.card C
  let s := Fintype.card S
  let ec : Fin p ≃ C := (Fintype.equivFin C).symm
  let es : Fin s ≃ S := (Fintype.equivFin S).symm
  let E : Fin p ⊕ Fin s ↪ Fin n := ⟨Sum.elim (fun j => (ec j).val) (fun j => (es j).val), by
    intro a b h
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (ec.injective (Subtype.ext h))
      | inr j =>
        have hi := (ec i).property
        have hj := (es j).property
        change (ec i).val=(es j).val at h
        rw [h,hj] at hi
        omega
    | inr i =>
      cases b with
      | inl j =>
        have hi := (es i).property
        have hj := (ec j).property
        change (es i).val=(ec j).val at h
        rw [h,hj] at hi
        omega
      | inr j => exact congrArg Sum.inr (es.injective (Subtype.ext h))⟩
  let e := finSumFinEquiv.symm.toEmbedding.trans E
  have hcap (j : Fin (p+s)) : A (e j)=f05MixedCap p s j := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [f05MixedCap_left]
      simp only [e,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
        finSumFinEquiv_symm_apply_castAdd]
      exact (ec i).property
    · rw [f05MixedCap_right]
      simp only [e,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
        finSumFinEquiv_symm_apply_natAdd]
      exact (es i).property
  have hz (j : Fin n) (hn : j∉Set.range e) : A j=0 := by
    have h₁ : A j≠1 := by
      intro h
      let i := es.symm ⟨j,h⟩
      apply hn
      refine ⟨finSumFinEquiv (Sum.inr i),?_⟩
      simp only [e,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
      exact congrArg Subtype.val (es.apply_symm_apply ⟨j,h⟩)
    have h₂ : A j≠2 := by
      intro h
      let i := ec.symm ⟨j,h⟩
      apply hn
      refine ⟨finSumFinEquiv (Sum.inl i),?_⟩
      simp only [e,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
      exact congrArg Subtype.val (ec.apply_symm_apply ⟨j,h⟩)
    have h := hA j
    omega
  have hm : (f05MixedCap p s).mapDomain e=A := by
    ext j
    by_cases h : j∈Set.range e
    · obtain ⟨i,rfl⟩ := h
      rw [Finsupp.mapDomain_apply_of_injective e.injective,hcap]
    · rw [Finsupp.mapDomain_of_notMem_range _ _ h,hz j h]
  have hp : p=(Finset.univ.filter fun i => A i=2).card := Fintype.card_subtype _
  have hs : s=(Finset.univ.filter fun i => A i=1).card := Fintype.card_subtype _
  dsimp only
  rw [←hp,←hs]
  exact ⟨e,hcap,hz,by rw [←hm,f05MapExponent_weight,f05MixedCap_weight]⟩

public theorem f05MixedCap_realizes {n : Nat} (A : F06Exponent n) (hA : ∀ j, A j≤2) :
    ∃ (p s : Nat) (e : Fin (p+s) ↪ Fin n),
      (∀ j, A (e j)=f05MixedCap p s j) ∧
      (∀ j ∉ Set.range e, A j=0) ∧ f06Weight A=2*p+s :=
  ⟨_,_,f05MixedCap_realizes_counts A hA⟩

#print axioms f05CapBoxProductMatrix_rank
#print axioms f05MixedCap_realizes

end PublicationFormalization.H1053
