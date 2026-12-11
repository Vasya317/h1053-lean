module

public import PublicationFormalization.H1053.F06ArchiveQuotient
public import PublicationFormalization.H1053.F02DegreeDominance
import Mathlib.Data.List.Sigma

namespace PublicationFormalization.H1053

/-- Keep an occurrence tag for every block, even when many blocks have
the same degree. Its first projection is the exact ordered F02 list. -/
@[expose] public def f06ArchiveFormList (counts : List Nat) : List (Nat × Nat) :=
  (List.range counts.length).reverse.flatMap fun a =>
    (List.range (counts[a]?.getD 0)).map fun j => (a, j)

public theorem f06ArchiveFormList_degrees (counts : List Nat) :
    (f06ArchiveFormList counts).map Prod.fst = f02DegreeList counts := by
  simp [f06ArchiveFormList, f02DegreeList, List.map_flatMap, Function.comp_def, List.map_const']

private theorem formList_mem (counts : List Nat) (a j : Nat) : (a, j) ∈ f06ArchiveFormList counts ↔
    ∃ h : a < counts.length, j < counts[a] := by
  simp only [f06ArchiveFormList, List.mem_flatMap, List.mem_reverse, List.mem_range,
    List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨d, hd, k, hk, rfl, rfl⟩
    refine ⟨hd, ?_⟩
    simpa [List.getElem?_eq_getElem hd] using hk
  · rintro ⟨h, hb⟩
    exact ⟨a, h, j, by simpa [List.getElem?_eq_getElem h] using hb, rfl, rfl⟩

private theorem formList_nodup (counts : List Nat) : (f06ArchiveFormList counts).Nodup := by
  rw [f06ArchiveFormList, List.nodup_flatMap]
  refine ⟨?_, (List.nodup_range (n := counts.length)).reverse.imp ?_⟩
  · intro a _
    exact List.nodup_range.map fun j k h => congrArg Prod.snd h
  · intro a b hab x hx hy
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨k, _, he⟩ := List.mem_map.mp hy
    exact hab (congrArg Prod.fst he)

private theorem formList_length (counts : List Nat) : (f02DegreeList counts).length =
    (f06ArchiveFormList counts).length := by
  rw [← f06ArchiveFormList_degrees, List.length_map]

private def formTag (counts : List Nat) (i : F02Blocks counts) : Nat × Nat :=
  (f06ArchiveFormList counts).get (Fin.cast (formList_length counts) i)

private theorem formTag_degree (counts : List Nat) (i : F02Blocks counts) :
    (formTag counts i).1 = f02SourceDegree counts i := by
  have h := congrArg (fun xs : List Nat => xs[i.val]?) (f06ArchiveFormList_degrees counts)
  have hi : i.val < (f06ArchiveFormList counts).length := (formList_length counts) ▸ i.isLt
  rw [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem i.isLt, Option.map_some] at h
  exact Option.some.inj h

private def formAt (counts : List Nat) (i : F02Blocks counts) : F06ArchiveForm counts := by
  have h := (formList_mem counts (formTag counts i).1 (formTag counts i).2).mp
    (List.get_mem (f06ArchiveFormList counts) (Fin.cast (formList_length counts) i))
  exact ⟨⟨(formTag counts i).1, h.choose⟩, ⟨(formTag counts i).2, h.choose_spec⟩⟩

private theorem formAt_bijective (counts : List Nat) : Function.Bijective (formAt counts) := by
  refine ⟨?_, ?_⟩
  · intro i j h
    have hh1 := congrArg (fun g : F06ArchiveForm counts => g.1.val) h
    have hh2 := congrArg (fun g : F06ArchiveForm counts => g.2.val) h
    have hh : formTag counts i = formTag counts j := Prod.ext hh1 hh2
    exact (Fin.cast_injective (formList_length counts))
      ((formList_nodup counts).injective_get hh)
  · intro a
    have hm := (formList_mem counts a.1.val a.2.val).mpr ⟨a.1.isLt, a.2.isLt⟩
    obtain ⟨q, hq⟩ := List.mem_iff_get.mp hm
    let i := Fin.cast (formList_length counts).symm q
    have hi : formTag counts i = (a.1.val, a.2.val) := by
      have he : Fin.cast (formList_length counts) i = q := Fin.ext rfl
      simpa only [formTag, he] using hq
    refine ⟨i, ?_⟩
    have h1 : (formAt counts i).1 = a.1 := Fin.ext (congrArg Prod.fst hi)
    have h2 : (formAt counts i).2.val = a.2.val := congrArg Prod.snd hi
    refine Sigma.ext h1 ?_
    generalize formAt counts i = x at h1 h2 ⊢
    rcases x with ⟨c, x⟩
    rcases a with ⟨e, a⟩
    dsimp only at h1 h2 ⊢
    subst e
    exact heq_of_eq (Fin.ext h2)

/-- A bijection from the ordered F02 slots to the F06 seed's degree/number
pairs. The degree coordinate is preserved pointwise. -/
public noncomputable def f06ArchiveFormOrder (counts : List Nat) : F02Blocks counts ≃ F06ArchiveForm counts :=
  Equiv.ofBijective (formAt counts) (formAt_bijective counts)

public theorem f06ArchiveFormOrder_degree (counts : List Nat) (i : F02Blocks counts) :
    (f06ArchiveFormOrder counts i).1.val = f02SourceDegree counts i := by
  unfold f06ArchiveFormOrder
  exact formTag_degree counts i

public theorem f06Columns_nodup (caps counts : List Nat) : (f06Columns caps counts).Nodup := by
  rw [f06Columns, List.nodup_flatMap]
  have hz : counts.zipIdx.Pairwise (fun a b => a.2 ≠ b.2) :=
    List.pairwise_map.mp (List.nodup_zipIdx_map_snd counts)
  refine ⟨?_, hz.imp ?_⟩
  · rintro ⟨count, degree⟩ _
    rw [List.nodup_flatMap]
    refine ⟨fun j _ => (f06Powers_nodup caps degree).map (fun a b h => congrArg (fun p => p.2.2) h),
      List.nodup_range.imp ?_⟩
    intro a b hab x hx hy
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨f, _, h⟩ := List.mem_map.mp hy
    exact hab (congrArg (fun p => p.2.1) h).symm
  · rintro ⟨ca, a⟩ ⟨cb, b⟩ hab x hx hy
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hx
    obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hy
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hj
    obtain ⟨f, _, h⟩ := List.mem_map.mp hk
    exact hab (congrArg Prod.fst h).symm

public abbrev F06ArchiveBlockColumn (caps counts : List Nat) :=
  Σ a : F06ArchiveForm counts, F06LayerIndex (exponentOfList caps.length caps) a.1.val

private noncomputable def blockColumnAt (caps counts : List Nat) (i : F06ArchiveColIndex caps counts) :
    F06ArchiveBlockColumn caps counts :=
  let h := f06ColumnAt_coordinates caps counts i
  ⟨⟨⟨(columnAt caps counts i).1, h.choose⟩, ⟨(columnAt caps counts i).2.1, h.choose_spec.1⟩⟩,
    ⟨exponentOfList caps.length (columnAt caps counts i).2.2, f06ColumnAt_mem_support caps counts i⟩⟩

private theorem blockColumnAt_bijective (caps counts : List Nat) : Function.Bijective (blockColumnAt caps counts) := by
  constructor
  · intro i j h
    have hd := congrArg (fun v : F06ArchiveBlockColumn caps counts => v.1.1.val) h
    have hb := congrArg (fun v : F06ArchiveBlockColumn caps counts => v.1.2.val) h
    have he := congrArg (fun v : F06ArchiveBlockColumn caps counts => v.2.val) h
    change exponentOfList caps.length (columnAt caps counts i).2.2 =
      exponentOfList caps.length (columnAt caps counts j).2.2 at he
    have hi := listOfExponent (f06ColumnAt_coordinates caps counts i).choose_spec.2.1.length_eq
    have hj := listOfExponent (f06ColumnAt_coordinates caps counts j).choose_spec.2.1.length_eq
    rw [he, hj] at hi
    exact (f06Columns_nodup caps counts).injective_get (Prod.ext hd (Prod.ext hb hi.symm))
  · rintro ⟨⟨a, b⟩, q⟩
    obtain ⟨i, ha, hb, hq⟩ := f06ColumnAt_exists caps counts a.val a.isLt b.val b.isLt q.val q.property
    refine ⟨i, ?_⟩
    have hdeg : (blockColumnAt caps counts i).1.1 = a := Fin.ext ha
    have hblock : (blockColumnAt caps counts i).1.2.val = b.val := hb
    have he : (blockColumnAt caps counts i).2.val = q.val := hq
    generalize blockColumnAt caps counts i = v at hdeg hblock he ⊢
    rcases v with ⟨⟨d, j⟩, e⟩
    dsimp only at hdeg hblock he ⊢
    subst d
    have h : j = b := Fin.ext hblock
    subst j
    exact congrArg (fun q => (⟨⟨a, b⟩, q⟩ : F06ArchiveBlockColumn caps counts)) (Subtype.ext he)

/-- Exact bijection from every archived matrix column to a seed form and
one surviving standard monomial of its source degree. -/
public noncomputable def f06ArchiveBlockColumnOrder (caps counts : List Nat) :
    F06ArchiveColIndex caps counts ≃ F06ArchiveBlockColumn caps counts :=
  Equiv.ofBijective (blockColumnAt caps counts) (blockColumnAt_bijective caps counts)

public theorem f06ArchiveBlockColumnOrder_coordinates (caps counts : List Nat) (i : F06ArchiveColIndex caps counts) :
    let j := f06ArchiveBlockColumnOrder caps counts i
    j.1.1.val = (columnAt caps counts i).1 ∧ j.1.2.val = (columnAt caps counts i).2.1 ∧
      j.2.val = exponentOfList caps.length (columnAt caps counts i).2.2 := by
  unfold f06ArchiveBlockColumnOrder
  exact ⟨rfl, rfl, rfl⟩

public abbrev F06F02Column (caps counts : List Nat) :=
  Σ i : F02Blocks counts, F06LayerIndex (exponentOfList caps.length caps) (f02SourceDegree counts i)

private def layerCast {n : Nat} (cap : F06Exponent n) {a b : Nat} (h : a = b) :
    F06LayerIndex cap a ≃ F06LayerIndex cap b := Equiv.cast (congrArg (F06LayerIndex cap) h)

private theorem layerCast_val {n : Nat} (cap : F06Exponent n) {a b : Nat} (h : a = b)
    (v : F06LayerIndex cap a) : (layerCast cap h v).val = v.val := by
  subst b
  rfl

private noncomputable def blockOrderAsF02 (caps counts : List Nat) :
    F06ArchiveBlockColumn caps counts ≃ F06F02Column caps counts :=
  Equiv.sigmaCongr (f06ArchiveFormOrder counts).symm fun a =>
    layerCast (exponentOfList caps.length caps) (by
      have h := f06ArchiveFormOrder_degree counts ((f06ArchiveFormOrder counts).symm a)
      rwa [Equiv.apply_symm_apply] at h)

public noncomputable def f06ArchiveF02ColumnOrder (caps counts : List Nat) :
    F06ArchiveColIndex caps counts ≃ F06F02Column caps counts :=
  (f06ArchiveBlockColumnOrder caps counts).trans (blockOrderAsF02 caps counts)

public theorem f06ArchiveF02ColumnOrder_coordinates (caps counts : List Nat) (i : F06ArchiveColIndex caps counts) :
    let j := f06ArchiveF02ColumnOrder caps counts i
    let a := f06ArchiveFormOrder counts j.1
    a.1.val = (columnAt caps counts i).1 ∧ a.2.val = (columnAt caps counts i).2.1 ∧
      j.2.val = exponentOfList caps.length (columnAt caps counts i).2.2 := by
  obtain ⟨hdeg, hblock, hq⟩ := f06ArchiveBlockColumnOrder_coordinates caps counts i
  let A := f06ArchiveFormOrder counts
  let z := f06ArchiveBlockColumnOrder caps counts i
  have h : A (f06ArchiveF02ColumnOrder caps counts i).1 = z.1 := by
    change A (A.symm z.1) = z.1
    exact A.apply_symm_apply _
  have hs : (f06ArchiveF02ColumnOrder caps counts i).2.val = z.2.val := by
    unfold f06ArchiveF02ColumnOrder blockOrderAsF02
    exact layerCast_val _ _ _
  dsimp only
  rw [h, hs]
  exact ⟨hdeg, hblock, hq⟩

end PublicationFormalization.H1053
