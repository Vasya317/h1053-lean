module

public import PublicationFormalization.H1053.F05CubicArchivePoint

open scoped BigOperators

namespace PublicationFormalization.H1053

/-- A covering family in every direct completion gives maximal rank in the
original list, even when it has smaller width than the target. The auxiliary
direct generators are removed, so they do not change the quotient. -/
public theorem f05LateRankWitness_of_completedCover {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (cs : List Nat) (u : Nat) (a : ι → Nat) (hu : u ≤ cs.sum) (ha : ∀ i, u+a i ≤ cs.sum)
    (choose : ∀ h, let cap := exponentOfList cs.length cs
      Fintype.card (F06LayerIndex cap u) ≤ Fintype.card (F05SocleConditionIndex cap a) + h →
      F05LayerCoverPoint K cap u (f05AppendDirectMultipliers a h)) :
    F06LateRankWitness K cs (fun i => u+a i) (cs.sum-u) := by
  let N := cs.sum
  let T := N-u
  let cap := exponentOfList cs.length cs
  let d (i : ι) := N-(u+a i)
  have hT : u+T = f06Weight cap := by rw [f06Weight_capsList]; dsimp only [T,N]; omega
  have hd (i : ι) : u+a i+d i = f06Weight cap := by
    rw [f06Weight_capsList]
    have h := ha i
    dsimp only [d,N]; omega
  have hc (h : Nat) (hw : Fintype.card (F06LayerIndex cap u) ≤
      Fintype.card (F05SocleConditionIndex cap a) + h) :
      ∃ z : F05SocleCoefficientIndex cap u (f05AppendDirectMultipliers a h) → K,
        Function.Surjective (f05MixedRelationMatrix cap (f05AppendDirectMultipliers a h)
          (f05AppendDirectDegrees d T h) u T hT (f05AppendDirectWeight cap a d u T h hT hd) z).mulVec := by
    obtain ⟨z,hz⟩ := choose h hw
    exact ⟨z,(f05MixedRelationMatrix_surjective_iff _ _ _ _ _ hT _ z).mpr hz⟩
  obtain ⟨z,hz⟩ := f05MixedMaximalRank_of_directCover cap a d u T hT hd hc
  let g := f05MixedFamily cap a d u hd z
  refine ⟨g,f05MixedFamily_homogeneous cap a d u hd z,?_⟩
  change Module.finrank K (f06LayerRelations cap T g d) = _
  rw [← f05MixedRelationMatrix_rank_eq_relations cap a d u T hT hd z,hz]
  have hrow : Fintype.card (F06LayerIndex cap u) = f06PowerCount cs T := by
    rw [f06BaselineLayer_card]
    exact (f06PowerCount_symmetric cs u hu).symm
  have hload : Fintype.card (F05SocleConditionIndex cap a) =
      lateRankLoad Finset.univ (f06PowerCount cs) N (fun i => u+a i) T := by
    rw [Fintype.card_sigma,lateRankLoad]
    apply Finset.sum_congr rfl
    intro i _
    have h := ha i
    have hdi : d i ≤ T := by dsimp only [d,T,N]; omega
    have hdelta : T-d i = a i := by dsimp only [d,T,N]; omega
    change Fintype.card (F06LayerIndex cap (a i)) =
      if d i ≤ T then f06PowerCount cs (T-d i) else 0
    rw [ite_eq_left hdi,hdelta,f06BaselineLayer_card]
  rw [hrow,hload]

private theorem cubicColumnCount (cs : List Nat) (c m l p : Nat) :
    Fintype.card (F05SocleConditionIndex (exponentOfList cs.length cs)
      (f05FixedBlockDegrees (f05CubicQuadraticDegrees c m) 1 l p)) =
        c*f06PowerCount cs 3 + m*f06PowerCount cs 2 + l*f06PowerCount cs 1 + p := by
  rw [Fintype.card_sigma,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
  let cap := exponentOfList cs.length cs
  change ((∑ _ : Fin c, Fintype.card (F06LayerIndex cap 3)) +
    (∑ _ : Fin m, Fintype.card (F06LayerIndex cap 2))) +
    ((∑ _ : Fin l, Fintype.card (F06LayerIndex cap 1)) +
    (∑ _ : Fin p, Fintype.card (F06LayerIndex cap 0))) = _
  have h0 : Fintype.card (F06LayerIndex cap 0) = 1 := by
    rw [f06BaselineLayer_card]
    have he := f06PowerCount_symmetric cs 0 (Nat.zero_le _)
    simpa only [Nat.sub_zero,f06BaselineCount_socle] using he.symm
  rw [h0,f06BaselineLayer_card,f06BaselineLayer_card,f06BaselineLayer_card]
  simp [Finset.sum_const,add_assoc]

/-- Cubic grid certificates now cover *both sides* of the target width for
each exact multiplicity list. In particular, the proof of injectivity below
target width uses only direct completion, not an assumption of independent
columns in an unrelated matrix. -/
public theorem f05CubicLayerLateRank_of_cover {K : Type*} [Field K]
    (cs : List Nat) (u c m l p : Nat) (hN : u+3 ≤ cs.sum)
    (covers : ∀ d, f06PowerCount cs u ≤ c*f06PowerCount cs 3 + m*f06PowerCount cs 2 +
        l*f06PowerCount cs 1 + d → F05FourBlockCoverPoint K (exponentOfList cs.length cs) u c m l d) :
    F06LateRankWitness K cs (fun i => u + f05FixedBlockDegrees (f05CubicQuadraticDegrees c m) 1 l p i)
      (cs.sum-u) := by
  classical
  apply f05LateRankWitness_of_completedCover cs u _ (by omega)
  · rintro ((i | i) | (i | i)) <;> dsimp [f05FixedBlockDegrees,f05CubicQuadraticDegrees] <;> omega
  · intro h
    dsimp only
    intro hw
    let cap := exponentOfList cs.length cs
    let b := f05FixedBlockDegrees (f05CubicQuadraticDegrees c m) 1 l p
    let b' := f05FixedBlockDegrees (f05CubicQuadraticDegrees c m) 1 l (p+h)
    let E : (((Fin c ⊕ Fin m) ⊕ (Fin l ⊕ Fin p)) ⊕ Fin h) ≃
        (Fin c ⊕ Fin m) ⊕ (Fin l ⊕ Fin (p+h)) :=
      (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumAssoc _ _ _).trans
        (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv)))
    have hE (i) : b' (E i) = f05AppendDirectMultipliers b h i := by
      rcases i with (((i | i) | (i | i)) | i) <;> rfl
    change Fintype.card (F06LayerIndex cap u) ≤ Fintype.card (F05SocleConditionIndex cap b)+h at hw
    rw [f06BaselineLayer_card,cubicColumnCount cs c m l p] at hw
    obtain ⟨z,hz⟩ := covers (p+h) (by omega)
    exact f05MixedAvoid_reindex cap _ b' u E hE z hz

private noncomputable def fourFibers {A : Type*} (a : A → Nat) (hb : ∀ i, a i ≤ 3) :
    (({i // a i = 3} ⊕ {i // a i = 2}) ⊕ ({i // a i = 1} ⊕ {i // a i = 0})) ≃ A where
  toFun := Sum.elim (Sum.elim Subtype.val Subtype.val) (Sum.elim Subtype.val Subtype.val)
  invFun i := if h : a i = 3 then .inl (.inl ⟨i,h⟩) else
    if h' : a i = 2 then .inl (.inr ⟨i,h'⟩) else
    if h'' : a i = 1 then .inr (.inl ⟨i,h''⟩) else .inr (.inr ⟨i,by have hi := hb i; omega⟩)
  left_inv := by
    rintro ((⟨i,hi⟩ | ⟨i,hi⟩) | (⟨i,hi⟩ | ⟨i,hi⟩)) <;> simp [hi]
  right_inv := by
    intro i
    dsimp only
    split
    · rfl
    · split
      · rfl
      · split <;> rfl

/-- The multiplicity result also applies to arbitrary lists with inactive
entries and repeated degrees, not just lists already stored in sorted order. -/
public theorem f05CubicLateRankWitness_of_cover {K ι : Type*} [Field K] [Fintype ι]
    (cs : List Nat) (u : Nat) (hN : u+3 ≤ cs.sum)
    (covers : ∀ c m l p,
      f06PowerCount cs u ≤ c*f06PowerCount cs 3 + m*f06PowerCount cs 2 + l*f06PowerCount cs 1+p →
      F05FourBlockCoverPoint K (exponentOfList cs.length cs) u c m l p)
    (b : ι → Nat) (hb : ∀ i, b i ≤ u+3) : F06LateRankWitness K cs b (cs.sum-u) := by
  classical
  apply f06LateRankWitness_add_inactive cs b u (by omega)
  let A := {i // u ≤ b i}
  let a (i : A) := b i.val-u
  let D (t : Nat) := Nat.card {i : A // a i = t}
  let E (t : Nat) : Fin (D t) ≃ {i : A // a i = t} :=
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card])).symm
  let F := (Equiv.sumCongr (Equiv.sumCongr (E 3) (E 2)) (Equiv.sumCongr (E 1) (E 0))).trans
    (fourFibers a (fun i => by have h := hb i.val; dsimp only [a]; omega))
  let v := f05FixedBlockDegrees (f05CubicQuadraticDegrees (D 3) (D 2)) 1 (D 1) (D 0)
  have hv (i) : a (F i) = v i := by
    rcases i with ((i | i) | (i | i))
    · exact (E 3 i).property
    · exact (E 2 i).property
    · exact (E 1 i).property
    · exact (E 0 i).property
  have hF (i : A) : u + v (F.symm i) = b i.val := by
    have h := hv (F.symm i)
    rw [Equiv.apply_symm_apply] at h
    change b i.val-u = v (F.symm i) at h
    have hi := i.property
    omega
  exact f06LateRankWitness_reindex cs _ (fun i : A => b i.val) (fun i => u+v i) F.symm hF
    (f05CubicLayerLateRank_of_cover cs u _ _ _ _ hN (covers _ _ _))

end PublicationFormalization.H1053
