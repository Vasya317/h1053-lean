module

public import PublicationFormalization.H1053.F06FastProjectedRows

namespace PublicationFormalization.H1053

public structure F06PreparedColumn where
  source : List Nat
  arity : Nat
  code : Nat
  key : BitVec 64

@[expose] public def f06PrepareColumns (seed : Nat)
    (columns : Array (Nat × Nat × List Nat)) (selected : List Nat) : List (Option F06PreparedColumn) :=
  selected.map fun i => (columns[i]?).map fun (degree, block, source) =>
    ⟨source, source.length, f06ListCode source, f06Key seed degree block⟩

@[expose] public def f06PreparedPackedProjection (caps target : List Nat)
    (columns : List (Option F06PreparedColumn)) : Nat :=
  let length := target.length
  let code := f06ListCode (f06Complement caps target)
  let wellShaped := caps.length == length
  f06PackBits (columns.map fun c => c.elim false fun p =>
    if wellShaped && (length == p.arity) &&
        (List.zipWith (fun a b => decide (a ≤ b)) p.source target).all id then
      (f06Mix64 (BitVec.ofNat 64 (code + p.code) ^^^ p.key)).getLsbD 0
    else false)

/-- Static column encodings are computed once per batch; the target encoding
is computed once per row. This is equal even for malformed arities. -/
public theorem f06PreparedPackedProjection_eq (caps target : List Nat) (seed : Nat)
    (columns : Array (Nat × Nat × List Nat)) (selected : List Nat) :
    f06PreparedPackedProjection caps target (f06PrepareColumns seed columns selected) =
      f06DirectPackedProjection caps target seed columns selected := by
  unfold f06PreparedPackedProjection f06PrepareColumns f06DirectPackedProjection
  dsimp only
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_def]
  cases h : columns[j]? with
  | none => rfl
  | some x =>
    obtain ⟨degree, block, source⟩ := x
    simp only [Option.map_some, Option.elim_some, f06ListBit, Bool.and_eq_true,
      beq_iff_eq]
    by_cases hshape : caps.length = target.length ∧ target.length = source.length
    · simp [hshape.1, hshape.2]
    · simp [hshape]

@[expose] public def f06CheckPreparedRows {t : Nat} (caps counts : List Nat) (u seed : Nat)
    (rows : Vector Nat t) (cols : List Nat) (a : Vector (BitVec t) t)
    (block : List (Fin t)) : Bool :=
  let targets := (f06Targets caps u).toArray
  let columns := f06PrepareColumns seed (f06Columns caps counts).toArray cols
  block.all fun i => decide
    ((targets[rows[i.val]]?).map (fun x => f06PreparedPackedProjection caps x columns) =
      some a[i.val].toNat)

public theorem f06CheckPreparedRows_eq {t : Nat} (caps counts : List Nat) (u seed : Nat)
    (rows : Vector Nat t) (cols : List Nat) (a : Vector (BitVec t) t) (block : List (Fin t)) :
    f06CheckPreparedRows caps counts u seed rows cols a block =
      f06CheckProjectedRows caps counts u seed rows cols a block := by
  rw [← f06CheckProjectedRowsDirect_eq]
  unfold f06CheckPreparedRows f06CheckProjectedRowsDirect
  simp only [f06PreparedPackedProjection_eq]

end PublicationFormalization.H1053
