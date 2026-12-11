module

public import PublicationFormalization.H1053.F05B5BoundaryCoverReplay
public import PublicationFormalization.H1053.F06TransferredWitness
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Tactic.IntervalCases

open scoped Matrix

namespace PublicationFormalization.H1053

private theorem columns_three_prefix (caps : List Nat) (p l m P L M : Nat)
    (hp : p ≤ P) (hl : l ≤ L) (hm : m ≤ M) :
    ∀ c ∈ f06Columns caps [p, l, m], c ∈ f06Columns caps [P, L, M] := by
  rintro ⟨d, j, e⟩ h
  obtain ⟨hd, hj, he⟩ := (f06Columns_mem caps [p, l, m] d j e).mp h
  have hd' : d < 3 := hd
  refine (f06Columns_mem caps [P, L, M] d j e).mpr ⟨hd', hj.trans_le ?_, he⟩
  interval_cases d <;> assumption

/-- Increasing counts keeps the old *degree, block and source monomial*
columns byte-identical at a fixed seed. The order may change; the proof
constructs the exact injective column map instead of assuming positions. -/
public theorem f05Archive_prefixSubmatrix {K : Type*} [Field K] (caps s t : List Nat) (u seed : Nat)
    (hs : ∀ c ∈ f06Columns caps s, c ∈ f06Columns caps t) :
    ∃ f : F06ArchiveColIndex caps s ↪ F06ArchiveColIndex caps t,
      ((f06ArchiveIntegralMatrix caps t u seed).map (Int.castRingHom K)).submatrix id f =
        (f06ArchiveIntegralMatrix caps s u seed).map (Int.castRingHom K) := by
  classical
  let A := List.Nodup.getEquiv (f06Columns caps s) (f06Columns_nodup caps s)
  let B := List.Nodup.getEquiv (f06Columns caps t) (f06Columns_nodup caps t)
  let C : {c // c ∈ f06Columns caps s} ↪ {c // c ∈ f06Columns caps t} :=
    ⟨fun x => ⟨x.val, hs x.val x.property⟩,
      fun _ _ h => Subtype.ext (congrArg (fun z : {c // c ∈ f06Columns caps t} => z.val) h)⟩
  let f := A.toEmbedding.trans (C.trans B.symm.toEmbedding)
  have he (j : F06ArchiveColIndex caps s) : columnAt caps t (f j) = columnAt caps s j :=
    congrArg Subtype.val (B.apply_symm_apply (C (A j)))
  refine ⟨f, ?_⟩
  funext i j
  simp only [Matrix.submatrix_apply, Matrix.map_apply, id_eq, f06ArchiveIntegralMatrix_entry, he]

private theorem rank_columns_submatrix {K X Y Z : Type*} [Field K]
    [Fintype X] [Fintype Y] [Fintype Z] (M : Matrix X Y K) (f : Z ↪ Y)
    (h : M.rank = Fintype.card Y) : (M.submatrix id f).rank = Fintype.card Z := by
  have hi : Function.Injective M.mulVec := by
    change Function.Injective M.mulVecLin
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have h0 := M.mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, h] at h0
    omega
  have hI : Function.Injective (M.submatrix id f).mulVecLin := by
    apply Matrix.mulVec_injective_iff.mpr
    have he : (M.submatrix id f).col = M.col ∘ f := rfl
    rw [he]
    exact (Matrix.mulVec_injective_iff.mp hi).comp _ f.injective
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hI, Module.finrank_fintype_fun_eq_card]

public theorem f05Archive_width_three (caps : List Nat) (p l m C Q : Nat)
    (h₀ : f06PowerCount caps 0 = 1) (h₁ : f06PowerCount caps 1 = C)
    (h₂ : f06PowerCount caps 2 = Q) :
    (f06Columns caps [p, l, m]).length = Q * m + C * l + p := by
  rw [f06Columns_count, f06ColumnCount]
  change p * f06PowerCount caps 0 + (l * f06PowerCount caps 1 +
    (m * f06PowerCount caps 2 + 0)) = _
  rw [h₀, h₁, h₂, mul_one, Nat.add_zero]
  ac_rfl

public theorem f05Archive_coverRank_of_subcounts {K : Type*} [Field K]
    (caps : List Nat) (u H a b q m l p seed : Nat)
    (hH : (f06Targets caps u).length = H)
    (ha : a ≤ m) (hb : b ≤ l) (hq : q ≤ p)
    (hRank : ((f06ArchiveIntegralMatrix caps [q, b, a] u seed).map (Int.castRingHom K)).rank = H) :
    ((f06ArchiveIntegralMatrix caps [p, l, m] u seed).map (Int.castRingHom K)).rank = H := by
  obtain ⟨f, hf⟩ := f05Archive_prefixSubmatrix (K := K) caps [q, b, a]
    [p, l, m] u seed (columns_three_prefix caps _ _ _ _ _ _ hq hb ha)
  refine le_antisymm ?_ ?_
  · have h := ((f06ArchiveIntegralMatrix caps [p, l, m] u seed).map
      (Int.castRingHom K)).rank_le_card_height
    rwa [Fintype.card_fin, hH] at h
  · have h := Matrix.rank_submatrix_le ((f06ArchiveIntegralMatrix caps [p, l, m] u seed).map
      (Int.castRingHom K)) id f
    rwa [hf, hRank] at h

/-- Fill to a square matrix with direct blocks then restrict back, so
certified surjectivity above the target width also proves maximal rank
for all shorter lists, with the same coefficient seed. -/
public theorem f05Archive_allCounts_of_cover {K : Type*} [Field K]
    (caps : List Nat) (u H C Q m l p : Nat)
    (width : ∀ p l m, (f06Columns caps [p, l, m]).length = Q * m + C * l + p)
    (coverRank : ∀ m l p, H ≤ Q * m + C * l + p →
      ∃ seed, ((f06ArchiveIntegralMatrix caps [p, l, m] u seed).map (Int.castRingHom K)).rank = H) :
    ∃ seed, ((f06ArchiveIntegralMatrix caps [p, l, m] u seed).map (Int.castRingHom K)).rank =
      min H (Q * m + C * l + p) := by
  let D := Q * m + C * l + p
  by_cases hD : H ≤ D
  · rw [min_eq_left hD]
    exact coverRank m l p hD
  · let P := p + (H - D)
    have hP : Q * m + C * l + P = H := by dsimp [P, D] at *; omega
    have hp : p ≤ P := Nat.le_add_right _ _
    obtain ⟨seed, hRank⟩ := coverRank m l P (by rw [hP])
    obtain ⟨f, hf⟩ := f05Archive_prefixSubmatrix (K := K) caps [p, l, m] [P, l, m] u seed
      (columns_three_prefix caps _ _ _ _ _ _ hp le_rfl le_rfl)
    refine ⟨seed, ?_⟩
    let M := (f06ArchiveIntegralMatrix caps [P, l, m] u seed).map (Int.castRingHom K)
    have hcol : M.rank = Fintype.card (F06ArchiveColIndex caps [P, l, m]) := by
      exact hRank.trans (hP.symm.trans ((width P l m).symm.trans (Fintype.card_fin _).symm))
    have h := rank_columns_submatrix M f hcol
    rw [hf] at h
    rw [min_eq_right (by omega : D ≤ H)]
    exact h.trans ((Fintype.card_fin _).trans (width p l m))

private theorem width (p l m : Nat) : (f06Columns f05B5BoundaryCaps [p, l, m]).length = 20 * m + 6 * l + p :=
  f05Archive_width_three _ p l m 6 20 (by decide +kernel) (by decide +kernel) (by decide +kernel)

public theorem f05B5Boundary_allCounts_maximalRank {K : Type*} [Field K] [CharZero K]
    (m l p : Nat) :
    ∃ seed, ((f06ArchiveIntegralMatrix f05B5BoundaryCaps [p, l, m] 3 seed).map (Int.castRingHom K)).rank =
      min 45 (20 * m + 6 * l + p) := by
  apply f05Archive_allCounts_of_cover _ 3 45 6 20 m l p width
  intro M L P hD
  obtain ⟨a, b, ha, hb, hp, ha3, hbmax⟩ := f05B5Boundary_reduceCover M L P hD
  obtain ⟨seed, hRank⟩ := f05B5Boundary_minimalCoverRank (K := K) a b ha3 hbmax
  exact ⟨seed, f05Archive_coverRank_of_subcounts _ 3 45 a b _ M L P seed
    (by decide +kernel) ha hb hp hRank⟩

/-- Translate all-counts matrix witnesses at the cubic dual degree into
the exact ideal-rank claim for an arbitrary finite generator list. -/
public theorem f05B5_lateRankWitness_of_allCounts {K : Type*} [Field K] [CharZero K]
    {ι : Type*} [Fintype ι] (caps : List Nat) (H C Q : Nat) (b : ι → Nat) (hb : ∀ i, b i ≤ 5)
    (hs : 5 ≤ caps.sum) (hH : Fintype.card (F06ArchiveRowIndex caps 3) = H)
    (width : ∀ p l m, (f06Columns caps [p, l, m]).length = Q * m + C * l + p)
    (hRank : ∀ m l p, ∃ seed, ((f06ArchiveIntegralMatrix caps [p, l, m] 3 seed).map
      (Int.castRingHom K)).rank = min H (Q * m + C * l + p)) :
    F06LateRankWitness K caps b (caps.sum - 3) := by
  let C (s : Nat) := Nat.card {i : {i // 3 ≤ b i} // b i.val = s}
  let p := C 3
  let l := C 4
  let m := C 5
  have hu : 3 ≤ caps.sum := by omega
  have hd (i : F02Blocks [p, l, m]) : f02SourceDegree [p, l, m] i ≤ caps.sum - 3 := by
    have h := f02SourceDegree_lt [p, l, m] i
    change f02SourceDegree [p, l, m] i < 3 at h
    omega
  have hcount (s : Nat) : C s = Nat.card {j : F02Blocks [p,l,m] // f06BlockExcess [p,l,m] 3 j = s} := by
    by_cases h : 3 ≤ s ∧ s ≤ 5
    · obtain ⟨hs3, hs5⟩ := h
      interval_cases s
      · exact (f06BlockExcess_multiplicity [p,l,m] 3 ⟨0, by change 0 < 3; decide⟩).symm
      · exact (f06BlockExcess_multiplicity [p,l,m] 3 ⟨1, by change 1 < 3; decide⟩).symm
      · exact (f06BlockExcess_multiplicity [p,l,m] 3 ⟨2, by change 2 < 3; decide⟩).symm
    · have he₁ : IsEmpty {i : {i // 3 ≤ b i} // b i.val = s} :=
        ⟨fun i => h ⟨i.property ▸ i.val.property, i.property ▸ hb i.val.val⟩⟩
      have he₂ : IsEmpty {j : F02Blocks [p,l,m] // f06BlockExcess [p,l,m] 3 j = s} := ⟨fun j => by
        have hj := f02SourceDegree_lt [p,l,m] j.val
        change f02SourceDegree [p,l,m] j.val < 3 at hj
        have he := j.property
        rw [f06BlockExcess] at he
        exact h (by omega)⟩
      exact (@Nat.card_of_isEmpty _ he₁).trans (@Nat.card_of_isEmpty _ he₂).symm
  obtain ⟨seed, hr⟩ := hRank m l p
  have hC := (Fintype.card_fin (f06Columns caps [p,l,m]).length).trans (width p l m)
  exact f06ArchiveRank_lateWitness_of_active_counts (K := K) caps [p,l,m] 3
    seed hu hd b hcount (hr.trans (congrArg₂ min hH.symm hC.symm))

public theorem f05B5Boundary_lateRankWitness {K : Type*} [Field K] [CharZero K]
    {ι : Type*} [Fintype ι] (b : ι → Nat) (hb : ∀ i, b i ≤ 5) :
    F06LateRankWitness K f05B5BoundaryCaps b 8 :=
  f05B5_lateRankWitness_of_allCounts _ 45 6 20 b hb (by decide +kernel) (by decide +kernel)
    width f05B5Boundary_allCounts_maximalRank

end PublicationFormalization.H1053
