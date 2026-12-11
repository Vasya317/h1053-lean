module

public import PublicationFormalization.H1053.F05CoverTransport
public import PublicationFormalization.H1053.F06TransferredWitness

namespace PublicationFormalization.H1053

/-- A checked full-row-rank integer matrix yields a cover point for the
actual capped socle pairing, with no restriction on the length of the
degree-count vector. Separate occurrences of each degree stay separate. -/
public theorem f05ArchiveFullRank_to_coverPoint {K : Type*} [Field K] [CharZero K]
    (cs counts : List Nat) (u seed : Nat) (hu : u ≤ cs.sum)
    (hd : ∀ i : F02Blocks counts, f02SourceDegree counts i ≤ cs.sum-u)
    (rank : ((f06ArchiveIntegralMatrix cs counts u seed).map (Int.castRingHom K)).rank =
      f06PowerCount cs u) :
    F05LayerCoverPoint K (exponentOfList cs.length cs) u (f02SourceDegree counts) := by
  classical
  let cap := exponentOfList cs.length cs
  let T := cs.sum-u
  let a := f02SourceDegree counts
  let d (i : F02Blocks counts) := cs.sum - (u + a i)
  have hT : u+T = f06Weight cap := by rw [f06Weight_capsList]; dsimp only [T]; omega
  have hgd (i : F02Blocks counts) : u+a i+d i = f06Weight cap := by
    have hi : a i ≤ T := hd i
    dsimp only [d]; omega
  have height : Fintype.card (F06ArchiveRowIndex cs u) = f06PowerCount cs u := by
    rw [Fintype.card_fin, f06Targets_count]
  have width : Fintype.card (F06ArchiveColIndex cs counts) = (f06Columns cs counts).length := Fintype.card_fin _
  have cover : Fintype.card (F06ArchiveRowIndex cs u) ≤ Fintype.card (F06ArchiveColIndex cs counts) := by
    rw [height, ← rank]
    exact Matrix.rank_le_card_width _
  have maximal : ((f06ArchiveIntegralMatrix cs counts u seed).map (Int.castRingHom K)).rank =
      min (Fintype.card (F06ArchiveRowIndex cs u)) (Fintype.card (F06ArchiveColIndex cs counts)) := by
    rw [min_eq_left cover,height,rank]
  obtain ⟨g,hg,hgR⟩ := f06ArchiveRank_lateWitness (K := K) cs counts u seed hu hd maximal
  change Module.finrank K (f06LayerRelations cap T g d) = _ at hgR
  rw [f06BlockExcess_load cs counts u hd, f06PowerCount_symmetric cs u hu,
    min_eq_left (by simpa only [height,width] using cover)] at hgR
  obtain ⟨z,hz⟩ := f05MixedPoint_rank_of_family cap a d u T hT hgd g hg
  refine ⟨z,(f05MixedRelationMatrix_surjective_iff cap a d u T hT hgd z).mp ?_⟩
  apply Matrix.mulVec_surjective_iff_rank_eq_card.mpr
  rw [hz,hgR,f06BaselineLayer_card]

end PublicationFormalization.H1053
