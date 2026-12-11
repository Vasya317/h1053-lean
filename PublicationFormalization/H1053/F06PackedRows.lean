module

public import PublicationFormalization.H1053.F06Enumeration
public import Mathlib.Data.Nat.Bitwise

namespace PublicationFormalization.H1053

private theorem f06OfFn_zipIdx {α : Type*} {n : Nat} (f : Fin n → α) :
    (List.ofFn f).zipIdx = (List.finRange n).map (fun i => (f i, i.val)) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [List.getElem_zipIdx]

private theorem f06Zip_ofFn {α β γ : Type*} {n : Nat} (op : α → β → γ)
    (f : Fin n → α) (g : Fin n → β) :
    List.zipWith op (List.ofFn f) (List.ofFn g) = List.ofFn (fun i => op (f i) (g i)) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

@[expose] public def f06ListCode (digits : List Nat) : Nat :=
  (digits.zipIdx.map fun (value, index) => value * 4 ^ index).sum

public theorem f06ListCode_ofFn {n : Nat} (digits : Fin n → Nat) :
    f06ListCode (List.ofFn digits) = f06TupleCode digits := by
  unfold f06ListCode f06TupleCode
  rw [f06OfFn_zipIdx, List.map_map]
  rfl

/-- The left argument is the archived cap shape. Incorrect arities fail
before evaluating divisibility or the 64-bit coefficient seed. -/
@[expose] public def f06ListBit (cap target source : List Nat)
    (seed degree block : Nat) : Bool :=
  if cap.length = target.length ∧ target.length = source.length then
    if (List.zipWith (fun a b => decide (a ≤ b)) source target).all id then
      (f06Mix64 ((BitVec.ofNat 64 (f06ListCode (f06Complement cap target) +
        f06ListCode source)) ^^^ f06Key seed degree block)).getLsbD 0
    else false
  else false

public theorem f06ListBit_ofFn {n : Nat} (cap target source : Fin n → Nat)
    (seed degree block : Nat) :
    f06ListBit (List.ofFn cap) (List.ofFn target) (List.ofFn source) seed degree block =
      f06TupleBit cap target source seed degree block := by
  have hdiv : (List.ofFn fun i => decide (source i ≤ target i)).all id =
      (List.finRange n).all (fun i => decide (source i ≤ target i)) := by
    have hm : (List.finRange n).map (fun i => decide (source i ≤ target i)) =
        List.ofFn (fun i => decide (source i ≤ target i)) := by
      simp [List.finRange, Function.comp_def]
    rw [← hm, List.all_map]
    rfl
  unfold f06ListBit f06TupleBit f06Complement
  simp only [List.length_ofFn, and_self, ite_true, f06Zip_ofFn, f06ListCode_ofFn, hdiv]

/-- Low bit first, matching the archived packed byte convention. -/
@[expose] public def f06PackBits : List Bool → Nat
  | [] => 0
  | b :: bits => Nat.bit b (f06PackBits bits)

public theorem f06PackBits_at (bits : List Bool) (j : Nat) (hj : j < bits.length) :
    (f06PackBits bits).testBit j = bits[j] := by
  induction bits generalizing j with
  | nil => simp at hj
  | cons b bs ih =>
    cases j with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ j =>
      exact (Nat.testBit_bit_succ j b _).trans (ih j (Nat.lt_of_succ_lt_succ hj))

@[expose] public def f06PackedColumnEntries (cap target : List Nat) (seed : Nat)
    (columns : List (Nat × Nat × List Nat)) : Nat :=
  f06PackBits (columns.map fun (degree, block, source) =>
    f06ListBit cap target source seed degree block)

public theorem f06PackedColumnEntries_at (cap target : List Nat) (seed : Nat)
    (columns : List (Nat × Nat × List Nat)) (j : Nat) (hj : j < columns.length) :
    (f06PackedColumnEntries cap target seed columns).testBit j =
      (let (degree, block, source) := columns[j]; f06ListBit cap target source seed degree block) := by
  unfold f06PackedColumnEntries
  rw [f06PackBits_at _ j (by simpa using hj), List.getElem_map]

public theorem f06PackedColumnEntries_protocolAt {n : Nat}
    (cap target source : F06Exponent n) (seed degree block : Nat)
    (columns : List (Nat × Nat × List Nat)) (j : Nat) (hj : j < columns.length)
    (hcol : columns[j] = (degree, block, List.ofFn fun i => source i)) :
    (f06PackedColumnEntries (List.ofFn fun i => cap i) (List.ofFn fun i => target i)
      seed columns).testBit j = f06ProtocolBit cap target source seed degree block := by
  rw [f06PackedColumnEntries_at _ _ _ _ _ hj, hcol]
  exact (f06ListBit_ofFn _ _ _ _ _ _).trans (f06TupleBit_eq cap target source seed degree block)

@[expose] public def f06ArchiveRow (caps counts : List Nat) (u seed i : Nat) : Option Nat :=
  (f06Targets caps u)[i]?.map (fun target =>
    f06PackedColumnEntries caps target seed (f06Columns caps counts))

/-- Column order in a selected minor may differ from the archive order. -/
@[expose] public def f06ProjectPackedRow (row : Nat) (columns : List Nat) : Nat :=
  f06PackBits (columns.map row.testBit)

public theorem f06ProjectPackedRow_at (row : Nat) (columns : List Nat)
    (j : Nat) (hj : j < columns.length) :
    (f06ProjectPackedRow row columns).testBit j = row.testBit columns[j] := by
  unfold f06ProjectPackedRow
  rw [f06PackBits_at _ j (by simpa using hj), List.getElem_map]

@[expose] public def f06ArchiveProjectedRow (caps counts : List Nat)
    (u seed i : Nat) (columns : List Nat) : Option Nat :=
  (f06ArchiveRow caps counts u seed i).map (fun row => f06ProjectPackedRow row columns)

public theorem f06ProjectAfterArchiveRow {caps counts : List Nat} {u seed i row : Nat}
    (h : f06ArchiveRow caps counts u seed i = some row) (columns : List Nat) :
    f06ArchiveProjectedRow caps counts u seed i columns =
      some (f06ProjectPackedRow row columns) := by
  rw [f06ArchiveProjectedRow, h, Option.map_some]

end PublicationFormalization.H1053
