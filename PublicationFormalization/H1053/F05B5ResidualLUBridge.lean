module

public import PublicationFormalization.H1053.F05B5ResidualReplay

namespace PublicationFormalization.H1053

/-- The packed rows are untrusted. Checking their agreement with the
actual projected rows lets the LU verification operate on literal words
without reducing the entire coefficient construction on every pivot. -/
public theorem F05B5ResidualPivot.rank_of_packed_lu {K : Type*} [Field K] [CharZero K]
    (r : F05B5ResidualPivot) (hw : r.widthCheck = true)
    (w l u : Vector (BitVec r.height) r.height) (blocks : List (List (Fin r.height)))
    (hcov : blocks.flatten = List.finRange r.height)
    (hrows : blocks.all (f06CheckProjectedRowsDirect r.caps r.counts 3 r.seed r.rows r.cols.toList w) = true)
    (hlu : blocks.all (checkBinaryLUByIterator w l u) = true) :
    ((f06ArchiveIntegralMatrix r.caps r.counts 3 r.seed).map (Int.castRingHom K)).rank =
      f06PowerCount r.caps 3 := by
  obtain ⟨_, hh, _⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp hw).1
  have ht : r.height = (f06Targets r.caps 3).length := hh.trans (f06Targets_count _ _).symm
  have hword (i : Fin r.height) : r.projected i = w[i.val].toNat := by
    have hm : i ∈ blocks.flatten := hcov ▸ List.mem_finRange i
    obtain ⟨bs, hbs, hi⟩ := List.mem_flatten.mp hm
    have hr := List.all_eq_true.mp (List.all_eq_true.mp hrows bs hbs) i hi
    have hp : i.val < (f06Targets r.caps 3).length := by rw [← ht]; exact i.isLt
    simp only [F05B5ResidualPivot.rows, Vector.getElem_ofFn,
      List.getElem?_toArray, List.getElem?_eq_getElem hp, Option.map_some,
      decide_eq_true_eq, Option.some.injEq] at hr
    simpa only [F05B5ResidualPivot.projected, List.getElem?_eq_getElem hp, Option.getD_some] using hr
  have heq : r.bits = w := by
    apply Vector.ext
    intro i hi
    simp only [F05B5ResidualPivot.bits, Vector.getElem_ofFn]
    rw [hword ⟨i,hi⟩, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  apply r.rank_of_det hw
  rw [heq]
  exact determinantOneOfCheckedIteratorLU w l u blocks hcov hlu

end PublicationFormalization.H1053
