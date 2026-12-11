module

public import PublicationFormalization.H1053.ModularMinor
public import Mathlib.LinearAlgebra.Matrix.Block

namespace PublicationFormalization.H1053

private def bitValue (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem bitValue_xor (a b : Bool) :
    bitValue (a ^^ b) = bitValue a + bitValue b := by
  cases a <;> cases b <;> decide

/-- The convention is that column zero is the least significant bit. -/
public def binaryMatrix {n : Nat} (rows : Vector (BitVec n) n) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j => bitValue ((rows[i.val]).getLsbD j.val)

public theorem binaryMatrix_entry {n : Nat} (rows : Vector (BitVec n) n) (i j : Fin n) :
    binaryMatrix rows i j = (if (rows[i.val]).getLsbD j.val then 1 else 0) := by
  unfold binaryMatrix bitValue
  rfl

/-- An elementary operation adds the source row to a distinct destination. -/
public structure BinaryRowAdd (n : Nat) where
  dst : Fin n
  src : Fin n
  distinct : dst ≠ src

@[expose] public def replayRowAdd {n : Nat} (rows : Vector (BitVec n) n)
    (step : BinaryRowAdd n) : Vector (BitVec n) n :=
  rows.set step.dst.val ((rows[step.dst.val]) ^^^ (rows[step.src.val])) step.dst.isLt

private theorem binaryMatrix_replayRowAdd {n : Nat} (rows : Vector (BitVec n) n)
    (step : BinaryRowAdd n) :
    binaryMatrix (replayRowAdd rows step) =
      (binaryMatrix rows).updateRow step.dst (binaryMatrix rows step.dst + binaryMatrix rows step.src) := by
  ext i j
  rw [Matrix.updateRow_apply]
  by_cases h : i = step.dst
  · subst i
    simp [binaryMatrix, replayRowAdd, bitValue_xor]
  · have hval : step.dst.val ≠ i.val := fun heq => h (Fin.ext heq.symm)
    simp [binaryMatrix, replayRowAdd, h, hval]

/-- An executable packed replay, not a determinant computation. -/
@[expose] public def replayRowAdds {n : Nat} (rows : Vector (BitVec n) n)
    (steps : List (BinaryRowAdd n)) : Vector (BitVec n) n :=
  steps.foldl replayRowAdd rows

public theorem determinantPreservedByReplay {n : Nat} (rows : Vector (BitVec n) n)
    (steps : List (BinaryRowAdd n)) :
    (binaryMatrix (replayRowAdds rows steps)).det = (binaryMatrix rows).det := by
  induction steps generalizing rows with
  | nil => rfl
  | cons step rest ih =>
    change (binaryMatrix (replayRowAdds (replayRowAdd rows step) rest)).det = _
    rw [ih, binaryMatrix_replayRowAdd, Matrix.det_updateRow_add_self _ step.distinct]

/-- Check just the bits needed by the upper-triangular determinant formula. -/
@[expose] public def unitUpperTriangularBits {n : Nat} (rows : Vector (BitVec n) n) : Bool :=
  (List.finRange n).all fun i =>
    (rows[i.val]).getLsbD i.val &&
      (List.finRange i.val).all fun j => !(rows[i.val]).getLsbD j.val

public theorem determinantOneOfCheckedReplay {n : Nat} (rows : Vector (BitVec n) n)
    (steps : List (BinaryRowAdd n))
    (hok : unitUpperTriangularBits (replayRowAdds rows steps) = true) :
    (binaryMatrix rows).det = 1 := by
  let out := replayRowAdds rows steps
  have hcheck : unitUpperTriangularBits out = true := hok
  unfold unitUpperTriangularBits at hcheck
  have hrow (i : Fin n) := List.all_eq_true.mp hcheck i (List.mem_finRange i)
  have htri : (binaryMatrix out).IsUpperTriangular := by
    intro i j hji
    have hj := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (hrow i)).2
      ⟨j.val, hji⟩ (List.mem_finRange _)
    have hz : (out[i.val]).getLsbD j.val = false := by
      simpa using hj
    change bitValue ((out[i.val]).getLsbD j.val) = 0
    rw [hz]
    rfl
  have hdiag (i : Fin n) : binaryMatrix out i i = 1 := by
    simp [binaryMatrix, bitValue, (Bool.and_eq_true_iff.mp (hrow i)).1]
  rw [← determinantPreservedByReplay rows steps, Matrix.det_of_isUpperTriangular htri]
  simp [hdiag]

/-- A checked replay of a maximal-size minor implies maximal rank in
characteristic zero. The caller must bind the packed inputs to that minor. -/
public theorem maximalRankOfCheckedReplay {m k F : Type*}
    [Fintype m] [Fintype k] [Field F] [CharZero F]
    {n : Nat} (A : Matrix m k ℤ) (r : Fin n → m) (c : Fin n → k)
    (rows : Vector (BitVec n) n) (steps : List (BinaryRowAdd n))
    (hsize : n = min (Fintype.card m) (Fintype.card k))
    (hbind : binaryMatrix rows = (A.map (Int.castRingHom (ZMod 2))).submatrix r c)
    (hok : unitUpperTriangularBits (replayRowAdds rows steps) = true) :
    (A.map (Int.castRingHom F)).rank = min (Fintype.card m) (Fintype.card k) := by
  apply maximalRankOfModTwoMinor A r c (by simpa using hsize)
  rw [← hbind, determinantOneOfCheckedReplay rows steps hok]
  exact one_ne_zero

@[expose] public def pivotSweepRows {n : Nat} (indices : List (Fin n))
    (rows : Vector (BitVec n) n) :
    Vector (BitVec n) n :=
  indices.foldl (fun current i =>
    (List.finRange i.val).foldl (fun acc j =>
      if (acc[i.val]).getLsbD j.val then
        replayRowAdd acc ⟨i, ⟨j.val, j.isLt.trans i.isLt⟩,
          fun h => (Nat.ne_of_lt j.isLt) (congrArg Fin.val h.symm)⟩
      else acc) current) rows

/-- When rows and columns are both in pivot-discovery order, the only
operations needed are adding an earlier row to a later one. -/
@[expose] public def pivotSweep {n : Nat} (rows : Vector (BitVec n) n) :
    Vector (BitVec n) n :=
  pivotSweepRows (List.finRange n) rows

private theorem det_replayRowAdd {n : Nat} (rows : Vector (BitVec n) n)
    (step : BinaryRowAdd n) :
    (binaryMatrix (replayRowAdd rows step)).det = (binaryMatrix rows).det := by
  rw [binaryMatrix_replayRowAdd, Matrix.det_updateRow_add_self _ step.distinct]

private theorem det_foldl {n : Nat} {α : Type*} (xs : List α)
    (f : Vector (BitVec n) n → α → Vector (BitVec n) n)
    (hf : ∀ rows x, (binaryMatrix (f rows x)).det = (binaryMatrix rows).det)
    (rows : Vector (BitVec n) n) :
    (binaryMatrix (xs.foldl f rows)).det = (binaryMatrix rows).det := by
  induction xs generalizing rows with
  | nil => rfl
  | cons x xs ih =>
    change (binaryMatrix (xs.foldl f (f rows x))).det = _
    rw [ih, hf]

public theorem determinantPreservedByPivotSweepRows {n : Nat}
    (indices : List (Fin n)) (rows : Vector (BitVec n) n) :
    (binaryMatrix (pivotSweepRows indices rows)).det = (binaryMatrix rows).det := by
  unfold pivotSweepRows
  apply det_foldl
  intro current i
  apply det_foldl
  intro acc j
  split
  · exact det_replayRowAdd _ _
  · rfl

public theorem determinantPreservedByPivotSweep {n : Nat}
    (rows : Vector (BitVec n) n) :
    (binaryMatrix (pivotSweep rows)).det = (binaryMatrix rows).det :=
  determinantPreservedByPivotSweepRows (List.finRange n) rows

public theorem determinantOneOfCheckedPivotSweep {n : Nat}
    (rows : Vector (BitVec n) n)
    (hok : unitUpperTriangularBits (pivotSweep rows) = true) :
    (binaryMatrix rows).det = 1 := by
  rw [← determinantPreservedByPivotSweep rows]
  exact determinantOneOfCheckedReplay (pivotSweep rows) [] hok

public theorem determinantPreservedByCheckedPivotSweepRows {n : Nat}
    (indices : List (Fin n)) (before after : Vector (BitVec n) n)
    (hok : pivotSweepRows indices before = after) :
    (binaryMatrix before).det = (binaryMatrix after).det := by
  rw [← hok, determinantPreservedByPivotSweepRows]

@[expose] public def packedProductRow {n : Nat}
    (left right : Vector (BitVec n) n) (i : Fin n) : BitVec n :=
  (List.finRange n).foldl (fun acc j =>
    acc ^^^ (if (left[i.val]).getLsbD j.val then right[j.val] else 0)) 0

private theorem bitValue_fold_xor {n : Nat} {α : Type*} (xs : List α)
    (f : α → BitVec n) (acc : BitVec n) (j : Nat) :
    bitValue ((xs.foldl (fun r x => r ^^^ f x) acc).getLsbD j) =
    bitValue (acc.getLsbD j) + (xs.map fun x => bitValue ((f x).getLsbD j)).sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons, BitVec.getLsbD_xor,
      bitValue_xor, add_assoc]

private theorem bitValue_packedProductRow {n : Nat}
    (left right : Vector (BitVec n) n) (i j : Fin n) :
    bitValue ((packedProductRow left right i).getLsbD j.val) =
      (binaryMatrix left * binaryMatrix right) i j := by
  unfold packedProductRow
  rw [bitValue_fold_xor, Matrix.mul_apply]
  rw [← List.toFinset_finRange n, List.sum_toFinset _ (List.nodup_finRange n)]
  have term (k : Fin n) :
      bitValue ((if (left[i.val]).getLsbD k.val then right[k.val] else 0).getLsbD j.val) =
      binaryMatrix left i k * binaryMatrix right k j := by
    change bitValue ((if (left[i.val]).getLsbD k.val then right[k.val] else 0).getLsbD j.val) =
      bitValue ((left[i.val]).getLsbD k.val) * bitValue ((right[k.val]).getLsbD j.val)
    cases (left[i.val]).getLsbD k.val <;> simp [bitValue]
  have hzero : bitValue ((0 : BitVec n).getLsbD j.val) = 0 := by
    simp [BitVec.getLsbD, bitValue]
  simp only [hzero, zero_add, term]

/-- Check a single row of `A = L * U` and both unit triangular shapes.
No writes or incremental states are used to validate a row. -/
@[expose] public def checkBinaryLUAt {n : Nat}
    (a l u : Vector (BitVec n) n) (i : Fin n) : Bool :=
  (decide (a[i.val] = packedProductRow l u i) &&
    (l[i.val]).getLsbD i.val && (u[i.val]).getLsbD i.val) &&
    (List.finRange n).all (fun j =>
      if i < j then !(l[i.val]).getLsbD j.val else
      if j < i then !(u[i.val]).getLsbD j.val else true)

@[expose] public def checkBinaryLURows {n : Nat}
    (a l u : Vector (BitVec n) n) (indices : List (Fin n)) : Bool :=
  indices.all (checkBinaryLUAt a l u)

public theorem determinantOneOfCheckedBinaryLU {n : Nat}
    (a l u : Vector (BitVec n) n) (blocks : List (List (Fin n)))
    (hcover : blocks.flatten = List.finRange n)
    (hvalid : blocks.all (checkBinaryLURows a l u) = true) :
    (binaryMatrix a).det = 1 := by
  have hr (i : Fin n) : checkBinaryLUAt a l u i = true := by
    have hmem : i ∈ blocks.flatten := hcover.symm ▸ List.mem_finRange i
    obtain ⟨xs, hxs, hi⟩ := List.mem_flatten.mp hmem
    exact List.all_eq_true.mp (List.all_eq_true.mp hvalid xs hxs) i hi
  have hbits (i : Fin n) :
      ((decide (a[i.val] = packedProductRow l u i) &&
        (l[i.val]).getLsbD i.val) && (u[i.val]).getLsbD i.val) = true :=
    (Bool.and_eq_true_iff.mp (hr i)).1
  have hshape (i j : Fin n) :
      (if i < j then !(l[i.val]).getLsbD j.val else
        if j < i then !(u[i.val]).getLsbD j.val else true) = true :=
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp (hr i)).2 j (List.mem_finRange j)
  have hprod : binaryMatrix a = binaryMatrix l * binaryMatrix u := by
    ext i j
    have hrow := of_decide_eq_true
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hbits i)).1).1
    change bitValue ((a[i.val]).getLsbD j.val) = _
    rw [hrow, bitValue_packedProductRow]
  have hlo : (binaryMatrix l).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    have he : (l[i.val]).getLsbD j.val = false := by
      have h := hshape i j
      rw [ite_eq_left hij] at h
      simpa using h
    change bitValue ((l[i.val]).getLsbD j.val) = 0
    rw [he]
    rfl
  have hup : (binaryMatrix u).IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    have he : (u[i.val]).getLsbD j.val = false := by
      have h := hshape i j
      rw [ite_eq_right (not_lt_of_gt hji), ite_eq_left hji] at h
      simpa using h
    change bitValue ((u[i.val]).getLsbD j.val) = 0
    rw [he]
    rfl
  have hl (i : Fin n) : binaryMatrix l i i = 1 := by
    have he := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hbits i)).1).2
    change bitValue ((l[i.val]).getLsbD i.val) = 1
    rw [he]
    rfl
  have hu (i : Fin n) : binaryMatrix u i i = 1 := by
    have he := (Bool.and_eq_true_iff.mp (hbits i)).2
    change bitValue ((u[i.val]).getLsbD i.val) = 1
    rw [he]
    rfl
  rw [hprod, Matrix.det_mul, Matrix.det_of_isLowerTriangular _ hlo,
    Matrix.det_of_isUpperTriangular hup]
  simp [hl, hu]

/-- Once the exact selected integral minor is bound to the packed binary
matrix, a checked binary LU certificate transfers maximal rank to any
field of characteristic zero. -/
public theorem maximalRankOfCheckedBinaryLU {m k F : Type*}
    [Fintype m] [Fintype k] [Field F] [CharZero F]
    {n : Nat} (A : Matrix m k ℤ) (r : Fin n → m) (c : Fin n → k)
    (a l u : Vector (BitVec n) n) (blocks : List (List (Fin n)))
    (hsize : n = min (Fintype.card m) (Fintype.card k))
    (hbind : binaryMatrix a = (A.map (Int.castRingHom (ZMod 2))).submatrix r c)
    (hcover : blocks.flatten = List.finRange n)
    (hvalid : blocks.all (checkBinaryLURows a l u) = true) :
    (A.map (Int.castRingHom F)).rank = min (Fintype.card m) (Fintype.card k) := by
  apply maximalRankOfModTwoMinor A r c (by simpa using hsize)
  rw [← hbind, determinantOneOfCheckedBinaryLU a l u blocks hcover hvalid]
  exact one_ne_zero

/-- Iterator form of the same packed product. It reads each right-hand row
sequentially, with the left mask passed as a value rather than re-indexed. -/
@[expose] public def packedProductByIterator {n : Nat} (mask : BitVec n)
    (right : List (BitVec n)) : BitVec n :=
  right.zipIdx.foldl (fun acc (row, index) =>
    if mask.getLsbD index then acc ^^^ row else acc) 0

private theorem zipIdx_toList_eq {n : Nat} (right : Vector (BitVec n) n) :
    right.toList.zipIdx = (List.finRange n).map (fun j => (right[j.val], j.val)) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [List.getElem_zipIdx]

public theorem packedProductByIterator_eq {n : Nat} (left right : Vector (BitVec n) n)
    (i : Fin n) :
    packedProductByIterator left[i.val] right.toList = packedProductRow left right i := by
  unfold packedProductByIterator packedProductRow
  rw [zipIdx_toList_eq, List.foldl_map]
  congr 1
  funext acc j
  dsimp
  split <;> simp_all

@[expose] public def checkBinaryLUAtIterator {n : Nat}
    (a l u : Vector (BitVec n) n) (i : Fin n) : Bool :=
  (decide (a[i.val] = packedProductByIterator l[i.val] u.toList) &&
    (l[i.val]).getLsbD i.val && (u[i.val]).getLsbD i.val) &&
    (List.finRange n).all (fun j =>
      if i < j then !(l[i.val]).getLsbD j.val else
      if j < i then !(u[i.val]).getLsbD j.val else true)

@[expose] public def checkBinaryLUByIterator {n : Nat}
    (a l u : Vector (BitVec n) n) (indices : List (Fin n)) : Bool :=
  indices.all (checkBinaryLUAtIterator a l u)

public theorem checkBinaryLUByIterator_eq {n : Nat}
    (a l u : Vector (BitVec n) n) (indices : List (Fin n)) :
    checkBinaryLUByIterator a l u indices = checkBinaryLURows a l u indices := by
  unfold checkBinaryLUByIterator checkBinaryLURows
  congr 1
  funext i
  simp [checkBinaryLUAtIterator, checkBinaryLUAt, packedProductByIterator_eq]

public theorem determinantOneOfCheckedIteratorLU {n : Nat}
    (a l u : Vector (BitVec n) n) (blocks : List (List (Fin n)))
    (hcover : blocks.flatten = List.finRange n)
    (hvalid : blocks.all (checkBinaryLUByIterator a l u) = true) :
    (binaryMatrix a).det = 1 := by
  apply determinantOneOfCheckedBinaryLU a l u blocks hcover
  have hf : checkBinaryLUByIterator a l u = checkBinaryLURows a l u :=
    funext (checkBinaryLUByIterator_eq a l u)
  rwa [← hf]

end PublicationFormalization.H1053
