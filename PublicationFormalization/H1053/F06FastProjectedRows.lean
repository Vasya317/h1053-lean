module

public import PublicationFormalization.H1053.F06ArchiveRank
import Lean.Elab.Tactic.Omega

namespace PublicationFormalization.H1053

private theorem packedBit_outside (bits : List Bool) (j : Nat) (hj : bits.length ≤ j) :
    (f06PackBits bits).testBit j = false := by
  induction bits generalizing j with
  | nil => simp [f06PackBits]
  | cons b bs ih =>
    cases j with
    | zero => simp at hj
    | succ j =>
      rw [f06PackBits, Nat.testBit_bit_succ]
      exact ih j (by simpa using hj)

/-- A selected row can be constructed directly in pivot order, without
ever allocating the raw row. Bounds are checked separately by the rank
bridge; a missing column contributes a zero bit, as in padded bit access. -/
@[expose] public def f06DirectPackedProjection (caps target : List Nat) (seed : Nat)
    (columns : Array (Nat × Nat × List Nat)) (selected : List Nat) : Nat :=
  f06PackBits (selected.map fun j =>
    (columns[j]?).elim false fun (degree, block, src) => f06ListBit caps target src seed degree block)

public theorem f06DirectPackedProjection_eq (caps target : List Nat) (seed : Nat)
    (columns : List (Nat × Nat × List Nat)) (selected : List Nat) :
    f06DirectPackedProjection caps target seed columns.toArray selected =
      f06ProjectPackedRow (f06PackedColumnEntries caps target seed columns) selected := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < selected.length
  · rw [f06DirectPackedProjection, f06PackBits_at _ i (by simp [hi]), List.getElem_map,
      f06ProjectPackedRow_at _ _ _ hi, List.getElem?_toArray]
    by_cases hj : selected[i] < columns.length
    · rw [List.getElem?_eq_getElem hj, f06PackedColumnEntries_at _ _ _ _ _ hj]
      rfl
    · rw [List.getElem?_eq_none (Nat.le_of_not_gt hj)]
      simp only [Option.elim_none, f06PackedColumnEntries]
      exact (packedBit_outside _ _ (by simpa using Nat.le_of_not_gt hj)).symm
  · unfold f06DirectPackedProjection f06ProjectPackedRow
    rw [packedBit_outside _ _ (by simpa using Nat.le_of_not_gt hi),
      packedBit_outside _ _ (by simpa using Nat.le_of_not_gt hi)]

@[expose] public def f06CheckProjectedRowsDirect {t : Nat} (caps counts : List Nat) (u seed : Nat)
    (rows : Vector Nat t) (cols : List Nat) (a : Vector (BitVec t) t)
    (block : List (Fin t)) : Bool :=
  let targets := (f06Targets caps u).toArray
  let columns := (f06Columns caps counts).toArray
  block.all fun i => decide
    ((targets[rows[i.val]]?).map (fun x => f06DirectPackedProjection caps x seed columns cols) =
      some a[i.val].toNat)

public theorem f06CheckProjectedRowsDirect_eq {t : Nat} (caps counts : List Nat) (u seed : Nat)
    (rows : Vector Nat t) (cols : List Nat) (a : Vector (BitVec t) t) (block : List (Fin t)) :
    f06CheckProjectedRowsDirect caps counts u seed rows cols a block =
      f06CheckProjectedRows caps counts u seed rows cols a block := by
  unfold f06CheckProjectedRowsDirect f06CheckProjectedRows f06ArchiveProjectedRow f06ArchiveRow
  dsimp only
  congr 1
  funext i
  simp only [List.getElem?_toArray, f06DirectPackedProjection_eq, Option.map_map]
  rfl

end PublicationFormalization.H1053
