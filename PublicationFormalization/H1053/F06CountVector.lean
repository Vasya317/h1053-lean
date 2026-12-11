module

public import PublicationFormalization.H1053.F06Enumeration

namespace PublicationFormalization.H1053

/-- Compute all coefficients through the cutoff with one shared suffix
vector per cap. Only the low coefficients of the product are needed. -/
@[expose] public def f06CountVector : List Nat → Nat → List Nat
  | [], cutoff => (List.range (cutoff + 1)).map (fun i => if i = 0 then 1 else 0)
  | cap :: caps, cutoff =>
    let prev := f06CountVector caps cutoff
    (List.range (cutoff + 1)).map (fun i =>
      ((List.range (min cap i + 1)).map (fun a => (prev[i - a]?).getD 0)).sum)

public theorem f06CountVector_correct (caps : List Nat) (cutoff : Nat) :
    f06CountVector caps cutoff = (List.range (cutoff + 1)).map (f06PowerCount caps) := by
  induction caps with
  | nil => rfl
  | cons cap caps ih =>
    simp only [f06CountVector, ih]
    apply List.map_congr_left
    intro i hi
    have hib : i < cutoff + 1 := List.mem_range.mp hi
    rw [f06PowerCount]
    congr 1
    apply List.map_congr_left
    intro a _
    have hb : i - a < cutoff + 1 := lt_of_le_of_lt (Nat.sub_le i a) hib
    rw [List.getElem?_map, List.getElem?_range hb]
    rfl

/-- Read a coefficient from the computed shared degree vector, with a proof
that it is the count from the original monomial enumerator. -/
public theorem f06CountVector_at (caps : List Nat) {cutoff i : Nat} (hi : i ≤ cutoff) :
    ((f06CountVector caps cutoff)[i]?).getD 0 = f06PowerCount caps i := by
  rw [f06CountVector_correct, List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le hi)]
  rfl

@[expose] public def f06FastDimensions (caps counts : List Nat) (u : Nat) : Nat × Nat :=
  let table := f06CountVector caps (max u counts.length)
  ((table[u]?).getD 0,
    (counts.zipIdx.map (fun (count, degree) => count * (table[degree]?).getD 0)).sum)

public theorem f06FastDimensions_correct (caps counts : List Nat) (u : Nat) :
    f06FastDimensions caps counts u =
      ((f06Targets caps u).length, (f06Columns caps counts).length) := by
  unfold f06FastDimensions
  rw [f06CountVector_correct, f06Targets_count, f06Columns_count]
  dsimp only
  have lookup (i : Nat) (hi : i ≤ max u counts.length) :
      ((((List.range (max u counts.length + 1)).map (f06PowerCount caps))[i]?).getD 0) =
        f06PowerCount caps i := by
    rw [List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le hi)]
    rfl
  rw [lookup u (le_max_left _ _), f06ColumnCount]
  apply congrArg (fun xs : List Nat => (f06PowerCount caps u, xs.sum))
  apply List.map_congr_left
  intro p hp
  have hb : p.2 < counts.length := by
    simpa using List.snd_lt_add_of_mem_zipIdx hp
  rw [lookup _ (le_trans (Nat.le_of_lt hb) (le_max_right _ _))]

end PublicationFormalization.H1053
