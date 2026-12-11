module

public import PublicationFormalization.H1053.F06PackedRows

namespace PublicationFormalization.H1053

@[expose] public noncomputable def exponentOfList (n : Nat) (xs : List Nat) : F06Exponent n :=
  Finsupp.equivFunOnFinite.symm (fun i => xs[i.val]?.getD 0)

public theorem listOfExponent {n : Nat} {xs : List Nat} (h : xs.length = n) :
    List.ofFn (fun i => exponentOfList n xs i) = xs := by
  apply List.ext_getElem (by simpa using h.symm)
  intro i hi hj
  simp [exponentOfList, List.getElem?_eq_getElem hj]

private theorem weightOfList {n : Nat} {xs : List Nat} (h : xs.length = n) :
    f06Weight (exponentOfList n xs) = xs.sum := by
  rw [← listOfExponent h, List.sum_ofFn]
  have he : List.ofFn (fun i => exponentOfList n xs i) = xs := listOfExponent h
  rw [he]
  rfl

public abbrev F06ArchiveRowIndex (caps : List Nat) (u : Nat) := Fin (f06Targets caps u).length
public abbrev F06ArchiveColIndex (caps counts : List Nat) := Fin (f06Columns caps counts).length

@[expose] public def targetAt (caps : List Nat) (u : Nat) (i : F06ArchiveRowIndex caps u) : List Nat :=
  (f06Targets caps u)[i.val]

@[expose] public def columnAt (caps counts : List Nat) (j : F06ArchiveColIndex caps counts) :
    Nat × Nat × List Nat := (f06Columns caps counts)[j.val]

private theorem targetProperties (caps : List Nat) (u : Nat) (hu : u ≤ caps.sum)
    (i : F06ArchiveRowIndex caps u) :
    List.Forall₂ (· ≤ ·) (targetAt caps u i) caps ∧
      (targetAt caps u i).sum = caps.sum - u :=
  (f06Targets_mem _ _ _ hu).mp (List.getElem_mem i.isLt)

private theorem columnProperties (caps counts : List Nat) (j : F06ArchiveColIndex caps counts) :
    List.Forall₂ (· ≤ ·) (columnAt caps counts j).2.2 caps ∧
      (columnAt caps counts j).2.2.sum = (columnAt caps counts j).1 :=
  let c := columnAt caps counts j
  have hm : c ∈ f06Columns caps counts := List.getElem_mem j.isLt
  ((f06Columns_mem _ _ _ _ _).mp (show (c.1, c.2.1, c.2.2) ∈ _ from hm)).choose_spec.2

public noncomputable def f06ArchiveIntegralMatrix (caps counts : List Nat) (u seed : Nat) :
    Matrix (F06ArchiveRowIndex caps u) (F06ArchiveColIndex caps counts) ℤ :=
  f06IntegralMatrix (exponentOfList caps.length caps)
    (fun i => exponentOfList caps.length (targetAt caps u i))
    (fun j => exponentOfList caps.length (columnAt caps counts j).2.2)
    (fun j => (columnAt caps counts j).1) (fun j => (columnAt caps counts j).2.1)
    (caps.sum - u) seed

public theorem f06ArchiveIntegralMatrix_entry (caps counts : List Nat) (u seed : Nat)
    (i : F06ArchiveRowIndex caps u) (j : F06ArchiveColIndex caps counts) :
    f06ArchiveIntegralMatrix caps counts u seed i j =
      ((f06SeededForm (exponentOfList caps.length caps) (caps.sum - u - (columnAt caps counts j).1)
        seed (columnAt caps counts j).1 (columnAt caps counts j).2.1) *
        MvPolynomial.monomial (exponentOfList caps.length (columnAt caps counts j).2.2) (1 : ℤ)).coeff
        (exponentOfList caps.length (targetAt caps u i)) := by
  unfold f06ArchiveIntegralMatrix
  exact f06IntegralMatrix_entry _ _ _ _ _ _ _ _ _

private theorem targetBound (caps : List Nat) (u : Nat) (hu : u ≤ caps.sum)
    (i : F06ArchiveRowIndex caps u) :
    exponentOfList caps.length (targetAt caps u i) ≤ exponentOfList caps.length caps := by
  intro k
  obtain ⟨hl, hb⟩ := List.forall₂_iff_get.mp (targetProperties caps u hu i).1
  have hk : k.val < (targetAt caps u i).length := hl.symm ▸ k.isLt
  simpa [exponentOfList, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem k.isLt] using
    hb k.val hk k.isLt

private theorem exponentOfList_ofFn {n : Nat} (a : F06Exponent n) :
    exponentOfList n (List.ofFn fun k => a k) = a := by
  ext k
  simp [exponentOfList]

public noncomputable def f06TargetPosition (caps : List Nat) (u : Nat) (hu : u ≤ caps.sum)
    (i : F06ArchiveRowIndex caps u) :
    {e // e ∈ f06Support (exponentOfList caps.length caps) (caps.sum - u)} :=
  ⟨_, (f06MemSupport _ _ _).mpr ⟨targetBound caps u hu i,
    (weightOfList (targetProperties caps u hu i).1.length_eq).trans
      (targetProperties caps u hu i).2⟩⟩

public theorem f06TargetPosition_val (caps : List Nat) (u : Nat) (hu : u ≤ caps.sum)
    (i : F06ArchiveRowIndex caps u) :
    (f06TargetPosition caps u hu i).val = exponentOfList caps.length (targetAt caps u i) := by
  unfold f06TargetPosition
  rfl

public theorem f06TargetPosition_bijective (caps : List Nat) (u : Nat) (hu : u ≤ caps.sum) :
    Function.Bijective (f06TargetPosition caps u hu) := by
  constructor
  · intro i j hij
    have h := congrArg Subtype.val hij
    rw [f06TargetPosition_val, f06TargetPosition_val] at h
    have hi := listOfExponent (targetProperties caps u hu i).1.length_eq
    have hj := listOfExponent (targetProperties caps u hu j).1.length_eq
    rw [h, hj] at hi
    exact (f06Targets_nodup caps u).injective_get hi.symm
  · intro e
    have hs := (f06Powers_supportOfFn (exponentOfList caps.length caps) e.val (caps.sum - u)).mpr e.property
    obtain ⟨hb, hw⟩ := (f06Powers_mem _ _ _).mp hs
    rw [listOfExponent rfl] at hb
    have hm := (f06Targets_mem caps _ u hu).mpr ⟨hb, hw⟩
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
    refine ⟨⟨i, hi⟩, Subtype.ext ?_⟩
    rw [f06TargetPosition_val]
    change exponentOfList caps.length ((f06Targets caps u)[i]'hi) = e.val
    rw [he, exponentOfList_ofFn]

public theorem f06ColumnAt_coordinates (caps counts : List Nat) (j : F06ArchiveColIndex caps counts) :
    ∃ h : (columnAt caps counts j).1 < counts.length,
      (columnAt caps counts j).2.1 < counts[(columnAt caps counts j).1] ∧
      List.Forall₂ (· ≤ ·) (columnAt caps counts j).2.2 caps ∧
      (columnAt caps counts j).2.2.sum = (columnAt caps counts j).1 :=
  (f06Columns_mem _ _ _ _ _).mp (List.getElem_mem j.isLt)

public theorem f06ColumnAt_mem_support (caps counts : List Nat) (j : F06ArchiveColIndex caps counts) :
    exponentOfList caps.length (columnAt caps counts j).2.2 ∈
      f06Support (exponentOfList caps.length caps) (columnAt caps counts j).1 := by
  have h := columnProperties caps counts j
  apply (f06Powers_supportOfFn _ _ _).mp
  rw [listOfExponent h.1.length_eq, listOfExponent rfl]
  exact (f06Powers_mem _ _ _).mpr h

public theorem f06ColumnAt_exists (caps counts : List Nat) (a : Nat) (ha : a < counts.length)
    (j : Nat) (hj : j < counts[a]) (e : F06Exponent caps.length)
    (he : e ∈ f06Support (exponentOfList caps.length caps) a) :
    ∃ i : F06ArchiveColIndex caps counts,
      (columnAt caps counts i).1 = a ∧ (columnAt caps counts i).2.1 = j ∧
      exponentOfList caps.length (columnAt caps counts i).2.2 = e := by
  have hs := (f06Powers_supportOfFn (exponentOfList caps.length caps) e a).mpr he
  obtain ⟨hb, hw⟩ := (f06Powers_mem _ _ _).mp hs
  rw [listOfExponent rfl] at hb
  have hm := (f06Columns_mem caps counts a j _).mpr ⟨ha, hj, hb, hw⟩
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
  have hc : columnAt caps counts ⟨i, hi⟩ = (a, j, List.ofFn fun k => e k) := he
  refine ⟨⟨i, hi⟩, congrArg Prod.fst hc, congrArg (fun x => x.2.1) hc, ?_⟩
  rw [show (columnAt caps counts ⟨i, hi⟩).2.2 = List.ofFn (fun k => e k) from congrArg (fun x => x.2.2) hc]
  exact exponentOfList_ofFn e

public theorem f06ArchivePackedMinor_eq {t : Nat} (caps counts : List Nat) (u seed : Nat)
    (hu : u ≤ caps.sum) (rows : Fin t → F06ArchiveRowIndex caps u)
    (cols : Fin t → F06ArchiveColIndex caps counts) (a : Vector (BitVec t) t)
    (hrows : ∀ i : Fin t, f06ArchiveProjectedRow caps counts u seed (rows i).val
      (List.ofFn (fun j => (cols j).val)) = some (a[i.val]).toNat) :
    binaryMatrix a = ((f06ArchiveIntegralMatrix caps counts u seed).map
      (Int.castRingHom (ZMod 2))).submatrix rows cols := by
  unfold f06ArchiveIntegralMatrix
  rw [f06MapIntegralMatrix _ _ _ _ _ _ _ (targetBound caps u hu)
    (fun i => (weightOfList (targetProperties caps u hu i).1.length_eq).trans
      (targetProperties caps u hu i).2)
    (fun j => (weightOfList (columnProperties caps counts j).1.length_eq).trans
      (columnProperties caps counts j).2)]
  ext i j
  have hi := hrows i
  unfold f06ArchiveProjectedRow f06ArchiveRow at hi
  rw [List.getElem?_eq_getElem (rows i).isLt] at hi
  simp only [Option.map_some, Option.some.injEq] at hi
  have hj : j.val < (List.ofFn (fun k : Fin t => (cols k).val)).length := by simp
  have hbits := congrArg (fun x : Nat => x.testBit j.val) hi
  rw [f06ProjectPackedRow_at _ _ _ hj, List.getElem_ofFn, BitVec.testBit_toNat] at hbits
  have h := f06PackedColumnEntries_protocolAt (exponentOfList caps.length caps)
    (exponentOfList caps.length (targetAt caps u (rows i)))
    (exponentOfList caps.length (columnAt caps counts (cols j)).2.2)
    seed (columnAt caps counts (cols j)).1 (columnAt caps counts (cols j)).2.1
    (f06Columns caps counts) (cols j).val (cols j).isLt (by
      rw [listOfExponent (columnProperties caps counts (cols j)).1.length_eq]
      rfl)
  rw [listOfExponent rfl, listOfExponent (targetProperties caps u hu (rows i)).1.length_eq] at h
  rw [binaryMatrix_entry, Matrix.submatrix_apply, f06BitMatrix_entry]
  change (if (a[i.val]).getLsbD j.val then 1 else 0) =
    (if f06ProtocolBit (exponentOfList caps.length caps)
      (exponentOfList caps.length (targetAt caps u (rows i)))
      (exponentOfList caps.length (columnAt caps counts (cols j)).2.2) seed
      (columnAt caps counts (cols j)).1 (columnAt caps counts (cols j)).2.1 then 1 else 0)
  rw [← h, ← hbits]
  rfl

public theorem f06ArchiveRankOfDet {t : Nat} {K : Type*} [Field K] [CharZero K]
    (caps counts : List Nat) (u seed : Nat) (hu : u ≤ caps.sum)
    (rows : Fin t → F06ArchiveRowIndex caps u) (cols : Fin t → F06ArchiveColIndex caps counts)
    (a : Vector (BitVec t) t)
    (hsize : t = min (f06Targets caps u).length (f06Columns caps counts).length)
    (hrows : ∀ i : Fin t, f06ArchiveProjectedRow caps counts u seed (rows i).val
      (List.ofFn (fun j => (cols j).val)) = some (a[i.val]).toNat)
    (hdet : (binaryMatrix a).det = 1) :
    ((f06ArchiveIntegralMatrix caps counts u seed).map (Int.castRingHom K)).rank = t := by
  apply (maximalRankOfModTwoMinor (f06ArchiveIntegralMatrix caps counts u seed) rows cols
    (by simpa using hsize) ?_).trans
  · simpa using hsize.symm
  · rw [← f06ArchivePackedMinor_eq caps counts u seed hu rows cols a hrows, hdet]
    exact one_ne_zero

@[expose] public def f06CheckIndexBounds {t : Nat} (indices : Vector Nat t) (bound : Nat) : Bool :=
  indices.toList.all (fun i => decide (i < bound))

private theorem indexBound {t bound : Nat} (indices : Vector Nat t)
    (h : f06CheckIndexBounds indices bound = true) (i : Fin t) : indices[i.val] < bound := by
  unfold f06CheckIndexBounds at h
  have hm : indices[i.val] ∈ indices.toList := by
    rw [List.mem_iff_getElem]
    exact ⟨i.val, by simp, by simp⟩
  exact of_decide_eq_true (List.all_eq_true.mp h _ hm)

private def boundedIndex {t bound : Nat} (v : Vector Nat t)
    (hv : f06CheckIndexBounds v bound = true) (i : Fin t) : Fin bound :=
  ⟨v[i.val], indexBound v hv i⟩

private theorem boundedIndexToList {t bound : Nat} (v : Vector Nat t)
    (hv : f06CheckIndexBounds v bound = true) :
    List.ofFn (fun i => (boundedIndex v hv i).val) = v.toList := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [boundedIndex]

@[expose] public def f06CheckProjectedRows {t : Nat} (caps counts : List Nat) (u seed : Nat)
    (rows : Vector Nat t) (cols : List Nat) (a : Vector (BitVec t) t)
    (block : List (Fin t)) : Bool :=
  block.all fun i => decide
    (f06ArchiveProjectedRow caps counts u seed rows[i.val] cols = some (a[i.val]).toNat)

public theorem f06ArchiveRankOfCheckedDet {t : Nat} {K : Type*} [Field K] [CharZero K]
    (caps counts : List Nat) (u seed : Nat) (hu : u ≤ caps.sum)
    (rows cols : Vector Nat t) (a : Vector (BitVec t) t)
    (hsize : t = min (f06Targets caps u).length (f06Columns caps counts).length)
    (hrow : f06CheckIndexBounds rows (f06Targets caps u).length = true)
    (hcol : f06CheckIndexBounds cols (f06Columns caps counts).length = true)
    (blocks : List (List (Fin t))) (hcover : blocks.flatten = List.finRange t)
    (hvalid : blocks.all (f06CheckProjectedRows caps counts u seed rows cols.toList a) = true)
    (hdet : (binaryMatrix a).det = 1) :
    ((f06ArchiveIntegralMatrix caps counts u seed).map (Int.castRingHom K)).rank = t := by
  apply f06ArchiveRankOfDet caps counts u seed hu (boundedIndex rows hrow)
    (boundedIndex cols hcol) a hsize _ hdet
  intro i
  rw [boundedIndexToList]
  change f06ArchiveProjectedRow caps counts u seed rows[i.val] cols.toList = some (a[i.val]).toNat
  have hm : i ∈ blocks.flatten := hcover ▸ List.mem_finRange i
  obtain ⟨block, hb, hi⟩ := List.mem_flatten.mp hm
  have hp := List.all_eq_true.mp hvalid block hb
  unfold f06CheckProjectedRows at hp
  exact of_decide_eq_true (List.all_eq_true.mp hp i hi)

end PublicationFormalization.H1053
