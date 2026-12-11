module

public import PublicationFormalization.H1053.F05B5ResidualCoverPlan
public import PublicationFormalization.H1053.F06FastProjectedRows

namespace PublicationFormalization.H1053

/-- A provisional residual minor. All dimensions, pivots, projections,
and determinant are checked by the consuming theorem. -/
public structure F05B5ResidualPivot where
  n : Nat
  cubes : Nat
  m : Nat
  l : Nat
  p : Nat
  height : Nat
  seed : Nat
  encoded : Nat

@[expose] public def F05B5ResidualPivot.shape (r : F05B5ResidualPivot) : Nat × Nat × Nat × Nat × Nat :=
  (r.n, r.cubes, r.m, r.l, r.p)

@[expose] public def F05B5ResidualPivot.caps (r : F05B5ResidualPivot) : List Nat :=
  List.replicate r.cubes 2 ++ List.replicate (r.n - r.cubes) 1

@[expose] public def F05B5ResidualPivot.counts (r : F05B5ResidualPivot) : List Nat := [r.p, r.l, r.m]

@[expose] public def F05B5ResidualPivot.rows (r : F05B5ResidualPivot) : Vector Nat r.height :=
  Vector.ofFn fun i => i.val

@[expose] public def F05B5ResidualPivot.cols (r : F05B5ResidualPivot) : Vector Nat r.height :=
  Vector.ofFn fun i => (r.encoded >>> (8 * i.val)) &&& 255

@[expose] public def F05B5ResidualPivot.projected (r : F05B5ResidualPivot) (i : Fin r.height) : Nat :=
  let target := ((f06Targets r.caps 3)[i.val]?).getD []
  f06DirectPackedProjection r.caps target r.seed (f06Columns r.caps r.counts).toArray r.cols.toList

@[expose] public def F05B5ResidualPivot.bits (r : F05B5ResidualPivot) : Vector (BitVec r.height) r.height :=
  Vector.ofFn fun i => BitVec.ofNat r.height (r.projected i)

@[expose] public def F05B5ResidualPivot.widthCheck (r : F05B5ResidualPivot) : Bool :=
  let H := f06PowerCount r.caps 3
  let D := f06ColumnCount r.caps r.counts
  decide (3 ≤ r.caps.sum ∧ r.height = H ∧ H ≤ D) && f06CheckIndexBounds r.cols D

@[expose] public def F05B5ResidualPivot.sweepCheck (r : F05B5ResidualPivot) : Bool :=
  unitUpperTriangularBits (pivotSweep r.bits)

private theorem pack_lt (bs : List Bool) : f06PackBits bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide +kernel
  | cons b bs ih =>
    simp only [f06PackBits, List.length_cons, pow_succ]
    cases b <;> simp [Nat.bit] <;> omega

private theorem projected_lt (r : F05B5ResidualPivot) (i : Fin r.height) : r.projected i < 2 ^ r.height := by
  unfold F05B5ResidualPivot.projected f06DirectPackedProjection
  have hb (xs : List Nat) (f : Nat → Bool) : f06PackBits (xs.map f) < 2 ^ xs.length := by
    have h := pack_lt (xs.map f)
    rwa [List.length_map] at h
  have ht : r.cols.toList.length = r.height := by simp
  exact (hb r.cols.toList _).trans_le (le_of_eq (congrArg (fun k : Nat => 2 ^ k) ht))

private theorem projected_checked (r : F05B5ResidualPivot) (hh : r.height = (f06Targets r.caps 3).length) :
    f06CheckProjectedRows r.caps r.counts 3 r.seed r.rows r.cols.toList
      r.bits (List.finRange r.height) = true := by
  simp only [← f06CheckProjectedRowsDirect_eq, f06CheckProjectedRowsDirect, List.all_eq_true, decide_eq_true_eq]
  intro i _
  have h : i.val < (f06Targets r.caps 3).length := by rw [← hh]; exact i.isLt
  simp only [F05B5ResidualPivot.rows, F05B5ResidualPivot.bits, Vector.getElem_ofFn]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (projected_lt r i)]
  unfold F05B5ResidualPivot.projected
  rw [List.getElem?_toArray, List.getElem?_eq_getElem h, Option.getD_some, Option.map_some]

/-- This shared checker works with either elimination or separately
checked triangular factors. A seed alone proves nothing. -/
public theorem F05B5ResidualPivot.rank_of_det {K : Type*} [Field K] [CharZero K]
    (r : F05B5ResidualPivot) (hw : r.widthCheck = true) (hd : (binaryMatrix r.bits).det = 1) :
    ((f06ArchiveIntegralMatrix r.caps r.counts 3 r.seed).map (Int.castRingHom K)).rank =
      f06PowerCount r.caps 3 := by
  obtain ⟨ha, hc⟩ := Bool.and_eq_true_iff.mp hw
  obtain ⟨hu, hh, hb⟩ := of_decide_eq_true ha
  have ht : r.height = (f06Targets r.caps 3).length := hh.trans (f06Targets_count _ _).symm
  have hrow : f06CheckIndexBounds r.rows (f06Targets r.caps 3).length = true := by
    rw [← ht]
    unfold f06CheckIndexBounds
    apply List.all_eq_true.mpr
    intro i hi
    rw [F05B5ResidualPivot.rows, Vector.toList_ofFn, List.mem_ofFn] at hi
    obtain ⟨j, rfl⟩ := hi
    exact decide_eq_true j.isLt
  have hcol : f06CheckIndexBounds r.cols (f06Columns r.caps r.counts).length = true := by
    simpa only [f06Columns_count] using hc
  have hr := f06ArchiveRankOfCheckedDet (K := K) r.caps r.counts 3 r.seed
    hu r.rows r.cols r.bits (by
      rw [f06Targets_count, f06Columns_count, min_eq_left hb]; exact hh) hrow hcol
    [List.finRange r.height] (by simp) (by simpa using projected_checked r ht) hd
  exact hr.trans hh

public theorem F05B5ResidualPivot.rank_of_sweep {K : Type*} [Field K] [CharZero K]
    (r : F05B5ResidualPivot) (hw : r.widthCheck = true) (hs : r.sweepCheck = true) :
    ((f06ArchiveIntegralMatrix r.caps r.counts 3 r.seed).map (Int.castRingHom K)).rank =
      f06PowerCount r.caps 3 :=
  r.rank_of_det hw (determinantOneOfCheckedPivotSweep r.bits hs)

end PublicationFormalization.H1053
