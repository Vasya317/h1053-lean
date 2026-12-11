module

public import PublicationFormalization.H1053.F05CubicCoverGrid
public import PublicationFormalization.H1053.F05ArchiveFullRankPoint

namespace PublicationFormalization.H1053

private abbrev slots (c m l p : Nat) := (Fin c ⊕ Fin m) ⊕ (Fin l ⊕ Fin p)

private def cubicTag (c m l p : Nat) : slots c m l p → F06ArchiveForm [p,l,m,c]
  | .inl (.inl i) => ⟨⟨3, by change 3 < 4; decide⟩,i⟩
  | .inl (.inr i) => ⟨⟨2, by change 2 < 4; decide⟩,i⟩
  | .inr (.inl i) => ⟨⟨1, by change 1 < 4; decide⟩,i⟩
  | .inr (.inr i) => ⟨⟨0, by change 0 < 4; decide⟩,i⟩

private theorem cubicTag_bijective (c m l p : Nat) : Function.Bijective (cubicTag c m l p) := by
  refine ⟨?_,?_⟩
  · intro i j h
    have hd := congrArg (fun t : F06ArchiveForm [p,l,m,c] => t.1.val) h
    have hk := congrArg (fun t : F06ArchiveForm [p,l,m,c] => t.2.val) h
    rcases i with ((i | i) | (i | i)) <;> rcases j with ((j | j) | (j | j))
    all_goals
      simp only [cubicTag] at hd hk
      first
      | contradiction
      | exact congrArg (fun x => Sum.inl (Sum.inl x)) (Fin.ext hk)
      | exact congrArg (fun x => Sum.inl (Sum.inr x)) (Fin.ext hk)
      | exact congrArg (fun x => Sum.inr (Sum.inl x)) (Fin.ext hk)
      | exact congrArg (fun x => Sum.inr (Sum.inr x)) (Fin.ext hk)
  · rintro ⟨d,i⟩
    fin_cases d
    · exact ⟨.inr (.inr i),rfl⟩
    · exact ⟨.inr (.inl i),rfl⟩
    · exact ⟨.inl (.inr i),rfl⟩
    · exact ⟨.inl (.inl i),rfl⟩

private theorem cubicCoverOfArchiveOrder {K : Type*} [Field K]
    (cs : List Nat) (u c m l p : Nat)
    (h : F05LayerCoverPoint K (exponentOfList cs.length cs) u (f02SourceDegree [p,l,m,c])) :
    F05FourBlockCoverPoint K (exponentOfList cs.length cs) u c m l p := by
  classical
  let counts := [p,l,m,c]
  let E : slots c m l p ≃ F02Blocks counts :=
    (Equiv.ofBijective (cubicTag c m l p) (cubicTag_bijective c m l p)).trans (f06ArchiveFormOrder counts).symm
  have hE (i : slots c m l p) : f02SourceDegree counts (E i) =
      f05FixedBlockDegrees (f05CubicQuadraticDegrees c m) 1 l p i := by
    rw [← f06ArchiveFormOrder_degree]
    change ((f06ArchiveFormOrder counts) ((f06ArchiveFormOrder counts).symm (cubicTag c m l p i))).1.val = _
    rw [Equiv.apply_symm_apply]
    rcases i with ((i | i) | (i | i)) <;> rfl
  obtain ⟨z,hz⟩ := h
  exact f05MixedAvoid_reindex _ _ _ u E hE z hz

/-- Certified four-count archive matrices supply actual endpoint cover
points without identifying generators that happen to have the same degree. -/
public theorem f05CubicArchiveFullRank_to_coverPoint {K : Type*} [Field K] [CharZero K]
    (cs : List Nat) (u c m l p seed : Nat) (hN : u+3 ≤ cs.sum)
    (hr : ((f06ArchiveIntegralMatrix cs [p,l,m,c] u seed).map (Int.castRingHom K)).rank = f06PowerCount cs u) :
    F05FourBlockCoverPoint K (exponentOfList cs.length cs) u c m l p := by
  let counts := [p,l,m,c]
  have hd (i : F02Blocks counts) : f02SourceDegree counts i ≤ cs.sum-u := by
    have hi := f02SourceDegree_lt counts i
    change f02SourceDegree counts i < 4 at hi
    omega
  exact cubicCoverOfArchiveOrder cs u c m l p
    (f05ArchiveFullRank_to_coverPoint cs counts u seed (by omega) hd hr)

/-- The F02 degree-dominance transfer yields a genuine polynomial family,
not a seed with the original archive coefficients. If the destination is
covering, its full rank also gives a point for the cubic endpoint grid. -/
public theorem f05CubicLateRank_to_coverPoint {K : Type*} [Field K]
    (cs : List Nat) (u c m l p : Nat) (hN : u+3 ≤ cs.sum)
    (hc : f06PowerCount cs u ≤ (f06Columns cs [p,l,m,c]).length)
    (h : F06LateRankWitness K cs (f06BlockExcess [p,l,m,c] u) (cs.sum-u)) :
    F05FourBlockCoverPoint K (exponentOfList cs.length cs) u c m l p := by
  classical
  let counts := [p,l,m,c]
  let cap := exponentOfList cs.length cs
  let T := cs.sum-u
  let a := f02SourceDegree counts
  let d (i : F02Blocks counts) := cs.sum-(u+a i)
  have hu : u≤cs.sum := by omega
  have hd (i : F02Blocks counts) : a i ≤ cs.sum-u := by
    have hi := f02SourceDegree_lt counts i
    change a i < 4 at hi
    omega
  have hT : u+T = f06Weight cap := by rw [f06Weight_capsList]; dsimp only [T]; omega
  have hdeg (i : F02Blocks counts) : u+a i+d i = f06Weight cap := by
    rw [f06Weight_capsList]
    have hi := hd i
    dsimp only [d]
    omega
  obtain ⟨g,hg,hr⟩ := h
  change Module.finrank K (f06LayerRelations cap T g d) =
    min (f06PowerCount cs (cs.sum-u))
      (lateRankLoad Finset.univ (f06PowerCount cs) cs.sum (f06BlockExcess counts u) (cs.sum-u)) at hr
  rw [f06BlockExcess_load cs counts u hd, f06PowerCount_symmetric cs u hu, min_eq_left hc] at hr
  obtain ⟨z,hz⟩ := f05MixedPoint_rank_of_family cap a d u T hT hdeg g hg
  apply cubicCoverOfArchiveOrder cs u c m l p
  refine ⟨z,(f05MixedRelationMatrix_surjective_iff cap a d u T hT hdeg z).mp ?_⟩
  apply Matrix.mulVec_surjective_iff_rank_eq_card.mpr
  rw [hz,hr,f06BaselineLayer_card]

public theorem f05CubicLayerCover_of_gridRanks {K : Type*} [Field K] [CharZero K]
    (cs : List Nat) (u c m l p : Nat) (hN : u+3 ≤ cs.sum)
    (hW : 0 < f06PowerCount cs 3) (hM : 0 < f06PowerCount cs 2) (hP : 0 < f06PowerCount cs 1)
    (h : f06PowerCount cs u ≤ c*f06PowerCount cs 3 + m*f06PowerCount cs 2 + l*f06PowerCount cs 1 + p)
    (grid : ∀ a b j d, (a,b,j,d) ∈ f05CubicLayerCoverGrid cs u →
      ∃ seed, ((f06ArchiveIntegralMatrix cs [d,j,b,a] u seed).map (Int.castRingHom K)).rank =
        f06PowerCount cs u) :
    F05FourBlockCoverPoint K (exponentOfList cs.length cs) u c m l p := by
  apply f05CubicLayerCover_of_grid cs u c m l p hN hW hM hP h
  intro a b j d hm
  obtain ⟨seed,hr⟩ := grid a b j d hm
  exact f05CubicArchiveFullRank_to_coverPoint cs u a b j d seed hN hr

end PublicationFormalization.H1053
