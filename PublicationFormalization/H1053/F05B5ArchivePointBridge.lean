module

public import PublicationFormalization.H1053.F05MixedPointBridge
public import PublicationFormalization.H1053.F06TransferredWitness

namespace PublicationFormalization.H1053

private def standardTag (m l p : Nat) : Fin m ⊕ (Fin l ⊕ Fin p) → F06ArchiveForm [p,l,m]
  | .inl i => ⟨⟨2, by change 2 < 3; decide⟩, i⟩
  | .inr (.inl j) => ⟨⟨1, by change 1 < 3; decide⟩, j⟩
  | .inr (.inr k) => ⟨⟨0, by change 0 < 3; decide⟩, k⟩

private theorem standardTag_degree (m l p : Nat) (i : Fin m ⊕ (Fin l ⊕ Fin p)) :
    (standardTag m l p i).1.val = f05QuadraticMixedDegrees m l p i := by
  rcases i with i | (i | i) <;> rfl

private theorem standardTag_bijective (m l p : Nat) : Function.Bijective (standardTag m l p) := by
  refine ⟨?_, ?_⟩
  · intro i j h
    have hd := congrArg (fun t : F06ArchiveForm [p,l,m] => t.1.val) h
    have hk := congrArg (fun t : F06ArchiveForm [p,l,m] => t.2.val) h
    rcases i with i | (i | i) <;> rcases j with j | (j | j)
    all_goals
      simp only [standardTag] at hd hk
      first
      | contradiction
      | exact congrArg Sum.inl (Fin.ext hk)
      | exact congrArg (fun x => Sum.inr (Sum.inl x)) (Fin.ext hk)
      | exact congrArg (fun x => Sum.inr (Sum.inr x)) (Fin.ext hk)
  · rintro ⟨j, k⟩
    have hj : j.val < 3 := j.isLt
    by_cases h0 : j.val = 0
    · have he : j = ⟨0, by change 0 < 3; decide⟩ := Fin.ext h0
      subst j
      exact ⟨.inr (.inr k), rfl⟩
    by_cases h1 : j.val = 1
    · have he : j = ⟨1, by change 1 < 3; decide⟩ := Fin.ext h1
      subst j
      exact ⟨.inr (.inl k), rfl⟩
    have hj2 : j.val = 2 := by omega
    have he : j = ⟨2, by change 2 < 3; decide⟩ := Fin.ext hj2
    subst j
    exact ⟨.inl k, rfl⟩

/-- Recover a point for the actual mixed socle matrix from a certified
full-row-rank archive-shaped matrix. The archive or generated column
order never identifies generator occurrences of equal degree. -/
public theorem f05QuadraticArchiveFullRank_to_avoidance {K : Type*} [Field K] [CharZero K]
    (cs : List Nat) (u m l p seed : Nat) (hN : u + 2 ≤ cs.sum)
    (hr : ((f06ArchiveIntegralMatrix cs [p,l,m] u seed).map (Int.castRingHom K)).rank =
      f06PowerCount cs u) :
    let cap := exponentOfList cs.length cs
    let a := f05QuadraticMixedDegrees m l p
    ∃ z : F05SocleCoefficientIndex cap u a → K,
      ∀ w : F06LayerIndex cap u → K, w ≠ 0 →
        (f05MixedSocleConstraints cap a u w).mulVec z ≠ 0 := by
  classical
  let cap := exponentOfList cs.length cs
  let a := f05QuadraticMixedDegrees m l p
  let counts := [p,l,m]
  let T := cs.sum - u
  let b := f06BlockExcess counts u
  let E : (Fin m ⊕ (Fin l ⊕ Fin p)) ≃ F02Blocks counts :=
    (Equiv.ofBijective (standardTag m l p) (standardTag_bijective m l p)).trans
      (f06ArchiveFormOrder counts).symm
  have hE (i : Fin m ⊕ (Fin l ⊕ Fin p)) : b (E i) = u + a i := by
    change u + f02SourceDegree counts (E i) = _
    rw [← f06ArchiveFormOrder_degree]
    change u + (f06ArchiveFormOrder counts ((f06ArchiveFormOrder counts).symm (standardTag m l p i))).1.val = _
    rw [Equiv.apply_symm_apply, standardTag_degree]
  have hu : u ≤ cs.sum := by omega
  have hd (i : F02Blocks counts) : f02SourceDegree counts i ≤ T := by
    have hi := f02SourceDegree_lt counts i
    change f02SourceDegree counts i < 3 at hi
    dsimp [T]; omega
  have hrow : Fintype.card (F06ArchiveRowIndex cs u) = f06PowerCount cs u := by
    rw [Fintype.card_fin, f06Targets_count]
  have hcol : Fintype.card (F06ArchiveColIndex cs counts) = (f06Columns cs counts).length := Fintype.card_fin _
  have hcover : Fintype.card (F06ArchiveRowIndex cs u) ≤ Fintype.card (F06ArchiveColIndex cs counts) := by
    have h := ((f06ArchiveIntegralMatrix cs counts u seed).map (Int.castRingHom K)).rank_le_card_width
    rwa [hr, ← hrow] at h
  have hr' : ((f06ArchiveIntegralMatrix cs counts u seed).map (Int.castRingHom K)).rank =
      min (Fintype.card (F06ArchiveRowIndex cs u)) (Fintype.card (F06ArchiveColIndex cs counts)) := by
    rw [min_eq_left hcover, hrow]
    exact hr
  have hA := f06ArchiveRank_lateWitness cs counts u seed hu hd hr'
  obtain ⟨g, hg, hgR⟩ := f06LateRankWitness_reindex cs T (fun i => u + a i) b E hE hA
  let d (i : Fin m ⊕ (Fin l ⊕ Fin p)) := cs.sum - (u + a i)
  have hT : u + T = f06Weight cap := by
    rw [f06Weight_capsList]; dsimp [T]; omega
  have hgd (i : Fin m ⊕ (Fin l ⊕ Fin p)) : u + a i + d i = f06Weight cap := by
    rw [f06Weight_capsList]
    have hai : a i ≤ 2 := by
      rcases i with i | (i | i)
      · exact le_rfl
      · change 1 ≤ 2; decide
      · change 0 ≤ 2; decide
    dsimp [d]; omega
  have hLoad : lateRankLoad Finset.univ (f06PowerCount cs) cs.sum (fun i => u + a i) T =
      (f06Columns cs counts).length := by
    rw [← f06BlockExcess_load cs counts u hd]
    unfold lateRankLoad
    apply Fintype.sum_equiv E
    intro i
    rw [show f06BlockExcess counts u (E i) = u + a i from hE i]
  obtain ⟨z, hz⟩ := f05MixedPoint_rank_of_family cap a d u T hT hgd g hg
  change Module.finrank K (f06LayerRelations cap T g d) = _ at hgR
  rw [hLoad] at hgR
  have hsym : f06PowerCount cs T = f06PowerCount cs u := f06PowerCount_symmetric cs u hu
  rw [hsym, min_eq_left (by simpa only [hrow, hcol] using hcover)] at hgR
  have hs : Function.Surjective (f05MixedRelationMatrix cap a d u T hT hgd z).mulVec := by
    apply Matrix.mulVec_surjective_iff_rank_eq_card.mpr
    rw [hz, hgR, f06BaselineLayer_card]
  exact ⟨z, (f05MixedRelationMatrix_surjective_iff cap a d u T hT hgd z).mp hs⟩

public theorem f05B5ArchiveFullRank_to_avoidance {K : Type*} [Field K] [CharZero K]
    (cs : List Nat) (m l p seed : Nat) (hN : 5 ≤ cs.sum)
    (hr : ((f06ArchiveIntegralMatrix cs [p,l,m] 3 seed).map (Int.castRingHom K)).rank =
      f06PowerCount cs 3) :
    let cap := exponentOfList cs.length cs
    let a := f05QuadraticMixedDegrees m l p
    ∃ z : F05SocleCoefficientIndex cap 3 a → K,
      ∀ w : F06LayerIndex cap 3 → K, w ≠ 0 →
        (f05MixedSocleConstraints cap a 3 w).mulVec z ≠ 0 :=
  f05QuadraticArchiveFullRank_to_avoidance cs 3 m l p seed hN hr

end PublicationFormalization.H1053
