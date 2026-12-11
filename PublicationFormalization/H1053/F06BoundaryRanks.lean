module

public import PublicationFormalization.H1053.F06HilbertSeries
import Mathlib.LinearAlgebra.Dimension.Finite

namespace PublicationFormalization.H1053

open scoped BigOperators

/-- Realize the maximum span dimension by placing an independent set in
the first slots and filling unused slots with zero. -/
private theorem existsMaximalSpan {K V α : Type*} [Field K] [Fintype α]
    [AddCommGroup V] [Module K V] [Module.Finite K V] :
    ∃ v : α → V, Module.finrank K (Submodule.span K (Set.range v)) =
      min (Module.finrank K V) (Fintype.card α) := by
  classical
  let m := min (Module.finrank K V) (Fintype.card α)
  obtain ⟨w, hw⟩ := exists_linearIndependent_of_le_finrank (R := K) (M := V)
    (show m ≤ Module.finrank K V from min_le_left _ _)
  let E := Fintype.equivFin α
  let v (a : α) : V := if h : (E a).val < m then w ⟨(E a).val, h⟩ else 0
  have heq : Submodule.span K (Set.range v) = Submodule.span K (Set.range w) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      by_cases h : (E a).val < m
      · simp only [v, dite_eq_left h]
        exact Submodule.subset_span ⟨_, rfl⟩
      · simp only [v, dite_eq_right h]
        exact Submodule.zero_mem _
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      let j' := Fin.castLE (show m ≤ Fintype.card α from min_le_right _ _) j
      apply Submodule.subset_span
      refine ⟨E.symm j', ?_⟩
      have ha : E (E.symm j') = j' := E.apply_symm_apply _
      have ha' : (E (E.symm j')).val < m := by rw [ha]; exact j.isLt
      simp only [v, dite_eq_left ha']
      congr 1
      apply Fin.ext
      change (E (E.symm j')).val = j.val
      exact congrArg (fun v : Fin (Fintype.card α) => v.val) ha
  exact ⟨v, by rw [heq, finrank_span_eq_card hw, Fintype.card_fin]⟩

/-- A layer with no positive-degree multipliers has an actual homogeneous
witness of maximal rank. A witness is for one layer; common genericity is a
separate argument. The statement includes an empty active family. -/
public theorem f06ExistsDirectOnlyMaximalRank {K ι : Type*} [Field K] [Fintype ι]
    (caps : List Nat) (T : Nat) (degree : ι → Nat) (hd : ∀ i, T ≤ degree i) :
    ∃ g : ι → MvPolynomial (Fin caps.length) K,
      (∀ i, (g i).IsHomogeneous (degree i)) ∧
      Module.finrank K (f06LayerRelations (exponentOfList caps.length caps) T g degree) =
        min (f06PowerCount caps T) (Fintype.card {i // degree i = T}) := by
  classical
  let cap := exponentOfList caps.length caps
  let H := MvPolynomial.homogeneousSubmodule (Fin caps.length) K T
  let f := (f06LayerProjection cap T).comp H.subtype
  let A := {i // degree i = T}
  let V := F06LayerIndex cap T → K
  obtain ⟨v, hv⟩ := existsMaximalSpan (K := K) (V := V) (α := A)
  have hsurj : Function.Surjective f := f06LayerProjection_surjectiveOnLayer cap T
  choose lifts hlifts using fun i : A => hsurj (v i)
  let g (i : ι) : MvPolynomial (Fin caps.length) K :=
    if hi : degree i = T then (lifts ⟨i, hi⟩).val else 0
  have hg (i : ι) : (g i).IsHomogeneous (degree i) := by
    by_cases hi : degree i = T
    · simp only [g, dite_eq_left hi, hi]
      exact (lifts ⟨i, hi⟩).property
    · simp only [g, dite_eq_right hi]
      exact (MvPolynomial.homogeneousSubmodule (Fin caps.length) K (degree i)).zero_mem
  refine ⟨g, hg, ?_⟩
  change Module.finrank K (f06LayerRelations cap T g degree) = _
  rw [f06LayerRelations_directOnly cap T g degree hg hd]
  have he : (fun i : A => f06LayerProjection cap T (g i.val)) = v := by
    funext i
    simp only [g, dite_eq_left i.property]
    exact hlifts i
  rw [he, hv]
  have hV : Module.finrank K V = f06PowerCount caps T := by
    change Module.finrank K (F06LayerIndex cap T → K) = _
    rw [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
      nsmul_eq_mul, mul_one, Finset.card_univ]
    exact f06BaselineLayer_card caps T
  rw [hV]

private theorem f06BaselineCount_degreeZero (caps : List Nat) : f06PowerCount caps 0 = 1 := by
  induction caps with
  | nil => simp [f06PowerCount]
  | cons c caps ih => simp [f06PowerCount, ih]

/-- Before a positive-degree multiplier enters, the expected number of
columns is precisely the number of active generator indices. -/
public theorem f06LateRankLoad_directOnly {ι : Type*} [Fintype ι]
    (caps : List Nat) (T : Nat) (b : ι → Nat) (hd : ∀ i, T ≤ caps.sum - b i) :
    lateRankLoad Finset.univ (f06PowerCount caps) caps.sum b T =
      Fintype.card {i // caps.sum - b i = T} := by
  classical
  unfold lateRankLoad
  have h (i : ι) : (if caps.sum - b i ≤ T then f06PowerCount caps (T - (caps.sum - b i)) else 0) =
      if caps.sum - b i = T then 1 else 0 := by
    rcases lt_or_eq_of_le (hd i) with hlt | heq
    · simp [not_le_of_gt hlt, ne_of_gt hlt]
    · simp [← heq, f06BaselineCount_degreeZero]
  simp_rw [h]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Fintype.card_subtype]
  rfl

/-- Exact rank hypothesis of §736 for ordinary degrees T ≤ N-B, with the
source list interpreted literally. All other layers remain separate. -/
public theorem f06ExistsLateBoundaryMaximalRank {K ι : Type*} [Field K] [Fintype ι]
    (caps : List Nat) (T B : Nat) (b : ι → Nat)
    (hT : T ≤ caps.sum - B) (hb : ∀ i, b i ≤ B) :
    ∃ g : ι → MvPolynomial (Fin caps.length) K,
      (∀ i, (g i).IsHomogeneous (caps.sum - b i)) ∧
      Module.finrank K (f06LayerRelations (exponentOfList caps.length caps) T g
        (fun i => caps.sum - b i)) =
        min (f06PowerCount caps T) (lateRankLoad Finset.univ (f06PowerCount caps) caps.sum b T) := by
  have hd (i : ι) : T ≤ caps.sum - b i := hT.trans (Nat.sub_le_sub_left (hb i) _)
  rw [f06LateRankLoad_directOnly caps T b hd]
  exact f06ExistsDirectOnlyMaximalRank caps T (fun i => caps.sum - b i) hd

end PublicationFormalization.H1053
