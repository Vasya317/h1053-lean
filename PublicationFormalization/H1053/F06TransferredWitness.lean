module

public import PublicationFormalization.H1053.F06ArchiveGradedRank
public import PublicationFormalization.H1053.F06B9Assembly

open scoped BigOperators

namespace PublicationFormalization.H1053

variable {K : Type*} [Field K]

/-- A block of source degree a at dual degree u is the generator with
index b=u+a in the Hilbert-series convention. -/
@[expose] public def f06BlockExcess (counts : List Nat) (u : Nat) (i : F02Blocks counts) : Nat :=
  u + f02SourceDegree counts i

/-- Repeated blocks encode exact multiplicities, not merely the total
number of generators. -/
public theorem f06BlockExcess_multiplicity (counts : List Nat) (u : Nat) (a : Fin counts.length) :
    Nat.card {i : F02Blocks counts // f06BlockExcess counts u i = u + a.val} = counts[a.val] := by
  classical
  let E := f06ArchiveFormOrder counts
  have he (i : F02Blocks counts) : f06BlockExcess counts u i = u + a.val ↔ (E i).1 = a := by
    change f06BlockExcess counts u i = _ ↔ (f06ArchiveFormOrder counts i).1 = a
    rw [f06BlockExcess, ← f06ArchiveFormOrder_degree counts i, Nat.add_left_cancel_iff, Fin.ext_iff]
  have hext (p q : F06ArchiveForm counts) (h₁ : p.1 = q.1) (h₂ : p.2.val = q.2.val) : p = q := by
    rcases p with ⟨d, i⟩
    rcases q with ⟨e, j⟩
    dsimp only at h₁ h₂ ⊢
    subst e
    exact congrArg (fun k => (⟨d, k⟩ : F06ArchiveForm counts)) (Fin.ext h₂)
  let F : {i : F02Blocks counts // f06BlockExcess counts u i = u + a.val} ≃ Fin counts[a.val] := {
    toFun i := ⟨(E i.val).2.val, (E i.val).2.isLt.trans_le
      (congrArg (fun j : Fin counts.length => counts[j.val]) ((he i.val).mp i.property)).le⟩
    invFun j := ⟨E.symm ⟨a, j⟩, (he _).mpr (congrArg Sigma.fst (E.apply_symm_apply ⟨a, j⟩))⟩
    left_inv i := by
      have h := (he i.val).mp i.property
      apply Subtype.ext
      apply E.injective
      rw [E.apply_symm_apply]
      exact hext _ _ h.symm rfl
    right_inv j := by
      apply Fin.ext
      exact congrArg (fun p : F06ArchiveForm counts => p.2.val) (E.apply_symm_apply ⟨a, j⟩) }
  exact (Nat.card_congr F).trans (Nat.card_fin _)

private theorem excess_degree (caps counts : List Nat) (u : Nat) (i : F02Blocks counts) :
    caps.sum - f06BlockExcess counts u i = caps.sum - u - f02SourceDegree counts i := by
  rw [f06BlockExcess]
  omega

/-- The Hilbert-series load counts exactly these archived columns. No
degree or multiplicity is lost in reading the transferred list. -/
public theorem f06BlockExcess_load (caps counts : List Nat) (u : Nat)
    (hd : ∀ i, f02SourceDegree counts i ≤ caps.sum - u) :
    lateRankLoad Finset.univ (f06PowerCount caps) caps.sum (f06BlockExcess counts u) (caps.sum - u) =
      (f06Columns caps counts).length := by
  let cap := exponentOfList caps.length caps
  let T := caps.sum - u
  let deg (i : F02Blocks counts) := caps.sum - f06BlockExcess counts u i
  have he (i : F02Blocks counts) : deg i ≤ T := by
    change caps.sum - f06BlockExcess counts u i ≤ T
    rw [excess_degree]
    exact Nat.sub_le _ _
  let E := (Equiv.subtypeUnivEquiv he).symm
  let F : F06F02Column caps counts ≃ F06ActiveColumn cap deg T :=
    Equiv.sigmaCongr E fun i => Equiv.cast (congrArg (F06LayerIndex cap) (by
      show _ = T - deg i
      change _ = T - (caps.sum - f06BlockExcess counts u i)
      rw [excess_degree, Nat.sub_sub_self (hd i)]))
  rw [← f06ActiveColumn_count]
  exact (Fintype.card_congr ((f06ArchiveF02ColumnOrder caps counts).trans F).symm).trans (Fintype.card_fin _)

private theorem rowCount (caps : List Nat) (u : Nat) (hu : u ≤ caps.sum) :
    (f06Targets caps u).length = f06PowerCount caps (caps.sum - u) := by
  let E := Equiv.ofBijective (f06TargetPosition caps u hu) (f06TargetPosition_bijective caps u hu)
  have h := Fintype.card_congr E
  rw [Fintype.card_fin, f06BaselineLayer_card] at h
  exact h

/-- An archived maximal-rank matrix is itself a Hilbert-series witness.
No transport edge, or extra rank premise on a polynomial tuple, is needed. -/
public theorem f06ArchiveRank_lateWitness (caps counts : List Nat) (u seed : Nat)
    (hu : u ≤ caps.sum) (hd : ∀ i, f02SourceDegree counts i ≤ caps.sum - u)
    (hr : ((f06ArchiveIntegralMatrix caps counts u seed).map (Int.castRingHom K)).rank =
      min (Fintype.card (F06ArchiveRowIndex caps u)) (Fintype.card (F06ArchiveColIndex caps counts))) :
    F06LateRankWitness K caps (f06BlockExcess counts u) (caps.sum - u) := by
  let v := f06ArchiveF02Coefficient K caps counts u seed
  obtain ⟨g, hg, hs, hi⟩ := f06Assembly_polynomialRank caps counts u hd v
  have hside := f06ArchiveAssembly_rank_iff (K := K) caps counts u seed hu hd
  have hdegree : (fun i => caps.sum - f06BlockExcess counts u i) =
      (fun i => caps.sum - u - f02SourceDegree counts i) := funext (excess_degree caps counts u)
  have hrow : Fintype.card (F06ArchiveRowIndex caps u) = f06PowerCount caps (caps.sum - u) :=
    (Fintype.card_fin _).trans (rowCount caps u hu)
  have hcol : Fintype.card (F06ArchiveColIndex caps counts) = (f06Columns caps counts).length :=
    Fintype.card_fin _
  unfold F06LateRankWitness
  rw [hdegree, f06BlockExcess_load caps counts u hd]
  refine ⟨g, fun i => by rw [excess_degree]; exact hg i, ?_⟩
  rw [← hrow, ← hcol]
  by_cases h : Fintype.card (F06ArchiveRowIndex caps u) ≤ Fintype.card (F06ArchiveColIndex caps counts)
  · rw [min_eq_left h, hrow]
    exact hs (hside.1.mpr (hr.trans (min_eq_left h)))
  · have h' := le_of_not_ge h
    rw [min_eq_right h', hcol]
    exact hi (hside.2.mpr (hr.trans (min_eq_right h')))

/-- A cover or injection on a checked F02 destination supplies the exact
rank witness type consumed by the common coefficient theorem. -/
public theorem f06TransferredLateRankWitness (caps witness target : List Nat) (u H D C : Nat)
    (hu : u ≤ caps.sum) (cover : Bool) (he : f02CheckEdge caps u H D C witness target cover = true)
    (v : ∀ j : F02Blocks target, f06CapLayer K (exponentOfList caps.length caps)
      (caps.sum - u - f02SourceDegree target j))
    (hr : if cover then Function.Surjective (F06CapArchiveAssembly K caps target u
      (f02CheckEdge_degree_bounds caps u H D C witness target cover he).2 v)
      else Function.Injective (F06CapArchiveAssembly K caps target u
        (f02CheckEdge_degree_bounds caps u H D C witness target cover he).2 v)) :
    F06LateRankWitness K caps (f06BlockExcess target u) (caps.sum - u) := by
  let hd := (f02CheckEdge_degree_bounds caps u H D C witness target cover he).2
  obtain ⟨g, hg, hs, hi⟩ := f06Assembly_polynomialRank caps target u hd v
  let T := caps.sum - u
  let R := f06LayerRelations (exponentOfList caps.length caps) T g (fun i => T - f02SourceDegree target i)
  have hdegree : (fun i => caps.sum - f06BlockExcess target u i) =
      (fun i => T - f02SourceDegree target i) := funext (excess_degree caps target u)
  have hside := f02CheckEdge_targetSide caps u H D C witness target cover he
  have hdim := (f02CheckEdge_dimensions caps u H D C witness target cover he).2
  have hh : f06PowerCount caps T = H := (rowCount caps u hu).symm.trans (congrArg Prod.fst hdim)
  have hw : (f06Columns caps target).length = C := congrArg Prod.snd hdim
  unfold F06LateRankWitness
  rw [hdegree, f06BlockExcess_load caps target u hd]
  refine ⟨g, fun i => by rw [excess_degree]; exact hg i, ?_⟩
  change Module.finrank K R = min (f06PowerCount caps T) (f06Columns caps target).length
  cases cover
  · have hc : C ≤ H := hside
    exact (hi hr).trans (min_eq_right (hw.trans_le (hc.trans_eq hh.symm))).symm
  · have hc : H ≤ C := hside
    exact (hs hr).trans (min_eq_left (hh.trans_le (hc.trans_eq hw.symm))).symm

/-- Both archive transfer directions deliver an ordinary witness for the
destination multiplicities ready for a common-coefficient proof. -/
public theorem f06ArchiveEdge_lateWitness [CharZero K] (caps witness target : List Nat)
    (u H D C seed : Nat) (hu : u ≤ caps.sum) (cover : Bool)
    (he : f02CheckEdge caps u H D C witness target cover = true)
    (hr : ((f06ArchiveIntegralMatrix caps witness u seed).map (Int.castRingHom K)).rank =
      if cover then Fintype.card (F06ArchiveRowIndex caps u) else Fintype.card (F06ArchiveColIndex caps witness)) :
    F06LateRankWitness K caps (f06BlockExcess target u) (caps.sum - u) := by
  cases cover
  · obtain ⟨v, hv⟩ := f06ArchiveFullColRank_transfer caps witness target u H D C seed hu he hr
    exact f06TransferredLateRankWitness caps witness target u H D C hu false he v hv
  · obtain ⟨v, hv⟩ := f06ArchiveFullRowRank_transfer caps witness target u H D C seed hu he hr
    exact f06TransferredLateRankWitness caps witness target u H D C hu true he v hv

/-- Reintroducing the original inactive generators does not affect the
rank witness in this layer. -/
public theorem f06LateRankWitness_add_inactive {ι : Type*} [Fintype ι] (caps : List Nat)
    (b : ι → Nat) (u : Nat) (hu : u ≤ caps.sum)
    (h : F06LateRankWitness K caps (fun i : {i // u ≤ b i} => b i.val) (caps.sum - u)) :
    F06LateRankWitness K caps b (caps.sum - u) := by
  classical
  let cap := exponentOfList caps.length caps
  let T := caps.sum - u
  let I := {i // u ≤ b i}
  let degree (i : ι) := caps.sum - b i
  obtain ⟨g, hg, hr⟩ := h
  let G (i : ι) := if hi : u ≤ b i then g ⟨i, hi⟩ else 0
  have hG (i : ι) : (G i).IsHomogeneous (degree i) := by
    by_cases hi : u ≤ b i
    · simpa only [G, dite_eq_left hi] using hg ⟨i, hi⟩
    · rw [show G i = 0 from dite_eq_right hi]
      exact (MvPolynomial.homogeneousSubmodule (Fin caps.length) K (degree i)).zero_mem
  have hrel : f06LayerRelations cap T G degree = f06LayerRelations cap T g (fun i : I => degree i.val) := by
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · rintro _ ⟨i, q, hq, rfl⟩
      by_cases hi : u ≤ b i
      · rw [show G i = g ⟨i, hi⟩ from dite_eq_left hi]
        exact Submodule.subset_span ⟨⟨i, hi⟩, q, hq, rfl⟩
      · rw [show G i = 0 from dite_eq_right hi, mul_zero, map_zero]
        exact Submodule.zero_mem _
    · rintro _ ⟨i, q, hq, rfl⟩
      apply Submodule.subset_span
      refine ⟨i.val, q, hq, ?_⟩
      rw [show G i.val = g i from dite_eq_left i.property]
  have hload : lateRankLoad Finset.univ (f06PowerCount caps) caps.sum b T =
      lateRankLoad Finset.univ (f06PowerCount caps) caps.sum (fun i : I => b i.val) T := by
    let f (i : ι) := if caps.sum - b i ≤ T then f06PowerCount caps (T - (caps.sum - b i)) else 0
    change (∑ i : ι, f i) = ∑ i : I, f i.val
    rw [← Finset.sum_subtype (Finset.univ.filter (fun i : ι => u ≤ b i))
      (fun i => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) f, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : u ≤ b i
    · rw [ite_eq_left hi]
    · rw [ite_eq_right hi]
      have hn : ¬ caps.sum - b i ≤ T := by dsimp [T]; omega
      exact ite_eq_right hn
  refine ⟨G, hG, ?_⟩
  change Module.finrank K (f06LayerRelations cap T G degree) = _
  rw [hrel, hload]
  exact hr

/-- Apply an archived edge to the manuscript's original list, preserving
all repeated degrees and reinstating the inactive occurrences. -/
public theorem f06ArchiveEdge_lateWitness_of_active_counts [CharZero K] {ι : Type*} [Fintype ι]
    (caps witness target : List Nat) (u H D C seed : Nat) (hu : u ≤ caps.sum)
    (cover : Bool) (he : f02CheckEdge caps u H D C witness target cover = true)
    (b : ι → Nat)
    (hcount : ∀ s, Nat.card {i : {i // u ≤ b i} // b i.val = s} =
      Nat.card {j : F02Blocks target // f06BlockExcess target u j = s})
    (hr : ((f06ArchiveIntegralMatrix caps witness u seed).map (Int.castRingHom K)).rank =
      if cover then Fintype.card (F06ArchiveRowIndex caps u) else Fintype.card (F06ArchiveColIndex caps witness)) :
    F06LateRankWitness K caps b (caps.sum - u) := by
  apply f06LateRankWitness_add_inactive caps b u hu
  apply f06LateRankWitness_of_multiplicities caps (caps.sum - u) _ (f06BlockExcess target u) hcount
  exact f06ArchiveEdge_lateWitness caps witness target u H D C seed hu cover he hr

/-- A direct archive rank also serves the original list, without treating
its repeated degrees as a set or discarding its inactive occurrences. -/
public theorem f06ArchiveRank_lateWitness_of_active_counts {ι : Type*} [Fintype ι]
    (caps counts : List Nat) (u seed : Nat) (hu : u ≤ caps.sum)
    (hd : ∀ i, f02SourceDegree counts i ≤ caps.sum - u) (b : ι → Nat)
    (hcount : ∀ s, Nat.card {i : {i // u ≤ b i} // b i.val = s} =
      Nat.card {j : F02Blocks counts // f06BlockExcess counts u j = s})
    (hr : ((f06ArchiveIntegralMatrix caps counts u seed).map (Int.castRingHom K)).rank =
      min (Fintype.card (F06ArchiveRowIndex caps u)) (Fintype.card (F06ArchiveColIndex caps counts))) :
    F06LateRankWitness K caps b (caps.sum - u) := by
  apply f06LateRankWitness_add_inactive caps b u hu
  apply f06LateRankWitness_of_multiplicities caps (caps.sum - u) _ (f06BlockExcess counts u) hcount
  exact f06ArchiveRank_lateWitness caps counts u seed hu hd hr

end PublicationFormalization.H1053
