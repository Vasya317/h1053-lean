module

public import PublicationFormalization.H1053.F05B5BoundaryMaxRank
public import PublicationFormalization.H1053.F06FastProjectedRows

namespace PublicationFormalization.H1053

@[expose] public def f05B5SevenCaps : List Nat := [2, 2, 2, 2, 1, 1, 1]

private abbrev Entry := Nat × Nat × Nat × Nat

-- Quadratic count, linear count, seed, and 59 seven-bit pivot indices.
-- These are new certificates for the stated profile, not archive members.
private def table : List Entry := [
    (0, 0, 1, 0xe9cb670ddab368c98af60a96a956b93ac4aa1221469911c407cf193a68c162a5ca1b26449101c3c58d182848710103050608080),
    (0, 1, 2, 0xe9ab772e1a326ccd82c62a57ab50b53ae4ca92a3409109f4470f1b3a68c962e50a9820488931e3448e182c50710182050008083),
    (0, 2, 2, 0xe9cb86ccda376abd92c62a572b50b53b04ca92a3409109f4470f1b3a68c962e50a9820488931e3448e182c50710182050008083),
    (0, 3, 1, 0xe9cb670dd8b564cda305eb95ad58a15274aa5221469911c407cf193a68c162a5ca1b26449101c3c58d182848710103050608080),
    (0, 4, 1, 0xe5d386ed99b568c592e609d62d4aad52f5299228468909c3e80f193a68c162a5ca1b26449101c3c58d182848710103050608080),
    (0, 5, 11, 0xe9cb866ddb3560c57b45cc96ab58a94a848992a7447d1a03c74da13868b992860b112a488131c3478c1628488001c1030c10085),
    (0, 6, 1, 0xe1d396ec9b3066d1ab15cb17a956a96a748992a8448d0a03e74e1b2e78b1a2a64c1424449901c3c58d182848710103050608080),
    (0, 7, 3, 0xddcba70d9a3564cd8b056bd6ac5c9d5294c8522350950223e78e98326cb9a3854a132c488901e3048e16345071018284020c002),
    (0, 8, 4, 0xddd346cc9c3572c19ac56c57ae529d52d50951a6429111f4078e9b385cc982a68994204888f2c3858d0a24504180c4020c04380),
    (0, 9, 1, 0xedbb86ce9ab460c99ad62bd72c56a94a74c9542348890a03a6cf983c70c9a2c54b941848991203c68b1c2440704280010c14184),
    (1, 0, 1, 0xe5c3a6ed5a3662cd82f64b96ac52ad42a4e991a14a9111c407cf193a68c162a5ca1b26449101c3c58d182848710103050608080),
    (1, 1, 3, 0xe9bb670d1cb26acd8af5cc162b5aa552450992a7428d1203c74e1b3e68c172c54a19224c8121e3448e18285871018284020c002),
    (1, 2, 1, 0xe1b3a72d1bb36ac98b05aa17ae58ad4aa4c9d2a3449109f3a80f1c3464c1b2e58a1526449101c3c58d182848710103050608080),
    (1, 3, 1, 0xe5c376ad993a68cd7b15ac172c56a92a9509d226448519f4078e193a6c998345cb152444a0e1a4058f182848710103050608080),
    (1, 4, 5, 0xe5d3768d58b866c9b305eb96ab58a942652912a34e88fa14078d1d3864d972c54c132248a101e3470c16283080e101031204280),
    (1, 5, 2, 0xedcb670d5a336ec59305eb55ac54a122e529d32546750a23e60e1a4078d963254997225090d203c70c142c40712142060004103),
    (2, 0, 2, 0xe1bba6ad9cb268cd7b160b96ac54ad3a85289223409929d3e78da13860d172864a96264888d203878c162848710182050008083),
    (2, 1, 3, 0xe9b3872ddab466c58325eb962d54ad427529922146951203e70f183648d1112285901a386192c3c39d2e4ca842818402020c005),
    (2, 2, 1, 0xe9bb866e5ab46cc97305ac57a758a94ab48a12a24c8501d3860f23367cd173248b111850a8e264068b1e2440704280010c14184),
    (3, 0, 1, 0xedd396ed9ab368c98ad5cc14ab50b17aa4a913a6408519f3c88e993668c1c2e50b15204c88d163c90c143838812000820610286)]

@[expose] public def f05B5SevenCounts (m l : Nat) : List Nat := [59 - 25 * m - 7 * l, l, m]

private def rows : Vector Nat 59 := Vector.ofFn fun i => i.val
private def cols (encoded : Nat) : Vector Nat 59 := Vector.ofFn fun i => (encoded >>> (7 * i.val)) &&& 127

private def projected (counts : List Nat) (seed : Nat) (pivots : Vector Nat 59) (i : Fin 59) : Nat :=
  let target := ((f06Targets f05B5SevenCaps 3)[i.val]?).getD []
  f06DirectPackedProjection f05B5SevenCaps target seed (f06Columns f05B5SevenCaps counts).toArray pivots.toList

private def bits (counts : List Nat) (seed : Nat) (pivots : Vector Nat 59) : Vector (BitVec 59) 59 :=
  Vector.ofFn fun i => BitVec.ofNat 59 (projected counts seed pivots i)

private theorem pack_lt (bs : List Bool) : f06PackBits bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide +kernel
  | cons b bs ih =>
    simp only [f06PackBits, List.length_cons, pow_succ]
    cases b <;> simp [Nat.bit] <;> omega

private theorem projected_lt (counts : List Nat) (seed : Nat) (pivots : Vector Nat 59) (i : Fin 59) :
    projected counts seed pivots i < 2 ^ 59 := by
  unfold projected f06DirectPackedProjection
  have hb (xs : List Nat) (f : Nat → Bool) : f06PackBits (xs.map f) < 2 ^ xs.length := by
    have h := pack_lt (xs.map f)
    rwa [List.length_map] at h
  have ht : pivots.toList.length = 59 := by simp
  exact (hb pivots.toList _).trans_le (le_of_eq (congrArg (fun k : Nat => 2 ^ k) ht))

private theorem projected_checked (counts : List Nat) (seed : Nat) (pivots : Vector Nat 59) :
    f06CheckProjectedRows f05B5SevenCaps counts 3 seed rows pivots.toList
      (bits counts seed pivots) (List.finRange 59) = true := by
  simp only [← f06CheckProjectedRowsDirect_eq, f06CheckProjectedRowsDirect, List.all_eq_true, decide_eq_true_eq]
  intro i _
  have h : i.val < (f06Targets f05B5SevenCaps 3).length := by
    have h59 : (f06Targets f05B5SevenCaps 3).length = 59 := by decide +kernel
    rw [h59]
    exact i.isLt
  simp only [rows, bits, Vector.getElem_ofFn]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (projected_lt counts seed pivots i)]
  unfold projected
  rw [List.getElem?_toArray, List.getElem?_eq_getElem h, Option.getD_some, Option.map_some]

private def valid (r : Entry) : Bool :=
  let (m, l, seed, encoded) := r
  let c := f05B5SevenCounts m l
  let pivots := cols encoded
  let H := f06PowerCount f05B5SevenCaps 3
  let D := f06ColumnCount f05B5SevenCaps c
  decide (59 = min H D) &&
    (f06CheckIndexBounds pivots D && unitUpperTriangularBits (pivotSweep (bits c seed pivots)))

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

private theorem checked0 : (table.take 4).all valid = true := by decide +kernel
private theorem checked4 : ((table.drop 4).take 4).all valid = true := by decide +kernel
private theorem checked8 : ((table.drop 8).take 4).all valid = true := by decide +kernel
private theorem checked12 : ((table.drop 12).take 4).all valid = true := by decide +kernel
private theorem checked16 : (table.drop 16).all valid = true := by decide +kernel

private theorem checked : table.all valid = true := by
  have hsplit : table = table.take 4 ++ (table.drop 4).take 4 ++ (table.drop 8).take 4 ++
      (table.drop 12).take 4 ++ table.drop 16 := by decide +kernel
  conv_lhs => rw [hsplit]
  simp only [List.all_append, checked0, checked4, checked8, checked12, checked16, Bool.and_self]

private theorem listed : table.map (fun (m, l, _, _) => (m, l)) =
    (List.range 4).flatMap (fun m => (List.range (f05CeilDiv (59 - 25 * m) 7 + 1)).map fun l => (m, l)) := by
  decide +kernel

private theorem minimalCoverRank {K : Type*} [Field K] [CharZero K]
    (m l : Nat) (hm : m ≤ 3) (hl : l ≤ f05CeilDiv (59 - 25 * m) 7) :
    ∃ seed, ((f06ArchiveIntegralMatrix f05B5SevenCaps (f05B5SevenCounts m l) 3 seed).map
      (Int.castRingHom K)).rank = 59 := by
  have hmem : (m, l) ∈ table.map (fun (m, l, _, _) => (m, l)) := by
    rw [listed]
    exact List.mem_flatMap.mpr ⟨m, List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨l, List.mem_range.mpr (Nat.lt_succ_of_le hl), rfl⟩⟩
  obtain ⟨r, hr, hp⟩ := List.mem_map.mp hmem
  rcases r with ⟨m', l', seed, encoded⟩
  change (m', l') = (m, l) at hp
  obtain ⟨hM, hL⟩ := Prod.mk.inj hp
  subst m'
  subst l'
  let c := f05B5SevenCounts m l
  let pivots := cols encoded
  let minor := bits c seed pivots
  have hv := List.all_eq_true.mp checked _ hr
  change (decide (59 = min (f06PowerCount f05B5SevenCaps 3) (f06ColumnCount f05B5SevenCaps c)) &&
    (f06CheckIndexBounds pivots (f06ColumnCount f05B5SevenCaps c) &&
      unitUpperTriangularBits (pivotSweep minor))) = true at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  refine ⟨seed, f06ArchiveRankOfCheckedDet f05B5SevenCaps c 3 seed (by decide +kernel)
    rows pivots minor ?_ (by decide +kernel) ?_ [List.finRange 59] (by simp)
    ?_ (determinantOneOfCheckedPivotSweep minor hv.2.2)⟩
  · rw [f06Targets_count, f06Columns_count]
    exact hv.1
  · rw [f06Columns_count]
    exact hv.2.1
  · rw [List.all_cons, List.all_nil, Bool.and_true]
    exact projected_checked c seed pivots

private theorem reduceCover (m l p : Nat) (hD : 59 ≤ 25 * m + 7 * l + p) :
    ∃ a b, a ≤ m ∧ b ≤ l ∧ 59 - 25 * a - 7 * b ≤ p ∧
      a ≤ 3 ∧ b ≤ f05CeilDiv (59 - 25 * a) 7 := by
  let a := min m 3
  let b := min l (f05CeilDiv (59 - 25 * a) 7)
  refine ⟨a, b, min_le_left _ _, min_le_left _ _, ?_, min_le_right _ _, min_le_right _ _⟩
  by_cases hm : m ≤ 3
  · have ha : a = m := min_eq_left hm
    by_cases hl : l ≤ f05CeilDiv (59 - 25 * a) 7
    · have hb : b = l := min_eq_left hl
      rw [ha, hb]
      omega
    · have hb : b = f05CeilDiv (59 - 25 * a) 7 := min_eq_right (by omega)
      have hcl : ∀ x : Nat, x ≤ 7 * f05CeilDiv x 7 := by
        intro x
        unfold f05CeilDiv
        have hx := Nat.div_add_mod x 7
        have hr := Nat.mod_lt x (by decide : 0 < 7)
        split <;> omega
      have h := hcl (59 - 25 * a)
      rw [hb]
      omega
  · have ha : a = 3 := min_eq_right (by omega)
    rw [ha]
    omega

private theorem width (p l m : Nat) : (f06Columns f05B5SevenCaps [p,l,m]).length = 25 * m + 7 * l + p :=
  f05Archive_width_three _ p l m 7 25 (by decide +kernel) (by decide +kernel) (by decide +kernel)

public theorem f05B5Seven_allCounts_maximalRank {K : Type*} [Field K] [CharZero K]
    (m l p : Nat) :
    ∃ seed, ((f06ArchiveIntegralMatrix f05B5SevenCaps [p, l, m] 3 seed).map
      (Int.castRingHom K)).rank = min 59 (25 * m + 7 * l + p) := by
  apply f05Archive_allCounts_of_cover _ 3 59 7 25 m l p width
  intro M L P hD
  obtain ⟨a, b, ha, hb, hp, ha3, hbmax⟩ := reduceCover M L P hD
  obtain ⟨seed, hRank⟩ := minimalCoverRank (K := K) a b ha3 hbmax
  exact ⟨seed, f05Archive_coverRank_of_subcounts _ 3 59 a b _ M L P seed
    (by decide +kernel) ha hb hp hRank⟩

public theorem f05B5Seven_lateRankWitness {K : Type*} [Field K] [CharZero K]
    {ι : Type*} [Fintype ι] (b : ι → Nat) (hb : ∀ i, b i ≤ 5) :
    F06LateRankWitness K f05B5SevenCaps b 8 :=
  f05B5_lateRankWitness_of_allCounts _ 59 7 25 b hb (by decide +kernel) (by decide +kernel)
    width f05B5Seven_allCounts_maximalRank

end PublicationFormalization.H1053
