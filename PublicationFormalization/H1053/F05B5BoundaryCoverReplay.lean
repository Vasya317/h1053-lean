module

public import PublicationFormalization.H1053.F05BoundaryShadowReplay
public import PublicationFormalization.H1053.F06ArchiveRank

namespace PublicationFormalization.H1053

private abbrev Entry := Nat × Nat × Nat × Nat

-- (quadratic blocks, linear blocks, coefficient seed, packed pivot column order).
-- New small witnesses for the existing boundary claim, not additional members
-- of the sealed B9 archive. Every listed pivot is checked against the matrix.
private def table : List Entry := [
    (0, 0, 7, 0x28b299e6aab9648e286069f79975c6d65184915d54cf40e34b28c2481851c1103002),
    (0, 1, 1, 0x2caea8e9a278a196692071f79b65a7575585944d244f40d38b20c2891c51021810c0),
    (0, 2, 2, 0x2caab9a9a249e08a58e17dc79b65a7575985544d048c44f38b20d2891c6143101002),
    (0, 3, 3, 0x2caeaa689e59a389f92181d79b65a7175985154d148d40f38a24c2c8187143100042),
    (0, 4, 7, 0x2caa6ae7969a238608a461f79b75759c5194916954cf40e34b28c2481851c1103002),
    (0, 5, 4, 0x2c96baa7a649a0a2389d85f71e6d765a6164954d43d140e3492cc288147183102001),
    (0, 6, 1, 0x2caea969a279a48e27e06a16de71d6155d649950f4114ce30b20a3491c51021810c0),
    (0, 7, 4, 0x2ba29b27aa69209638a17dc65b7967576985154d14903ce30d2ca209187143102001),
    (0, 8, 1, 0x2caa9a209e6b6592385c7da8986de7595d65114d540f38b48834724c18a1440c0042),
    (1, 0, 1, 0x2bb29aa6a258e79227617e071e6da6575585944d244f40d38b20c2891c51021810c0),
    (1, 1, 4, 0x2caeaa66a2496386781f89c79b75a61959755151340f48e3492cc288147183102001),
    (1, 2, 2, 0x29b2b9ea9a5923a207627dc85b59e61a6525d551340c3ce44b20d2891c6143101002),
    (1, 3, 2, 0x2ba29aac9e68e48a196071b69f61e5d47554906564533cd2ca387248306143101002),
    (1, 4, 2, 0x26b278eba65a24821aa27dd79b7196976164d45514903ce24434730b20a182141003),
    (1, 5, 1, 0x2eae89e6829aa496389c7da7986e17595d65114d540f38b48834724c18a1440c0042),
    (2, 0, 1, 0x2caa9a2b9a78e09257de89d85a65c6d76155924d444e34f2871501882c91023010c0),
    (2, 1, 1, 0x2caa89e49aba658238a17dd71b5986997975544cf3913522c81901c930a1440c0042),
    (3, 0, 1, 0x28b2ba67aa69648e281f7a171d6da6576135954543ce48d1420100433042462872c8)]

@[expose] public def f05B5BoundaryCoverCounts (m l : Nat) : List Nat := [45 - 20 * m - 6 * l, l, m]

private def rows : Vector Nat 45 := Vector.ofFn fun i => i.val

private def cols (encoded : Nat) : Vector Nat 45 := Vector.ofFn fun i => (encoded >>> (6 * i.val)) &&& 63

private def bits (counts : List Nat) (seed : Nat) (pivots : Vector Nat 45) : Vector (BitVec 45) 45 :=
  Vector.ofFn fun i => BitVec.ofNat 45
    ((f06ArchiveProjectedRow f05B5BoundaryCaps counts 3 seed i.val pivots.toList).getD 0)

private def valid (r : Entry) : Bool :=
  let (m, l, seed, encoded) := r
  let c := f05B5BoundaryCoverCounts m l
  let pivots := cols encoded
  let minor := bits c seed pivots
  let H := (f06Targets f05B5BoundaryCaps 3).length
  let D := (f06Columns f05B5BoundaryCaps c).length
  decide (45 = min H D) &&
    (f06CheckIndexBounds rows H && (f06CheckIndexBounds pivots D &&
      (f06CheckProjectedRows f05B5BoundaryCaps c 3 seed rows pivots.toList minor (List.finRange 45) &&
        unitUpperTriangularBits (pivotSweep minor))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem checked : table.all valid = true := by decide +kernel

private theorem listed : table.map (fun (m, l, _, _) => (m, l)) =
    (List.range 4).flatMap (fun m => (List.range (f05CeilDiv (45 - 20 * m) 6 + 1)).map fun l => (m, l)) := by
  decide +kernel

/-- Every minimal-width covering count pair has an exact rank-45 witness
over any field of characteristic zero. All 18 pairs and every pivot are
checked, not only sampled. -/
public theorem f05B5Boundary_minimalCoverRank {K : Type*} [Field K] [CharZero K]
    (m l : Nat) (hm : m ≤ 3) (hl : l ≤ f05CeilDiv (45 - 20 * m) 6) :
    ∃ seed, ((f06ArchiveIntegralMatrix f05B5BoundaryCaps (f05B5BoundaryCoverCounts m l) 3 seed).map
      (Int.castRingHom K)).rank = 45 := by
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
  have hv := List.all_eq_true.mp checked _ hr
  let c := f05B5BoundaryCoverCounts m l
  let pivots := cols encoded
  let minor := bits c seed pivots
  have hs : (45 = min (f06Targets f05B5BoundaryCaps 3).length (f06Columns f05B5BoundaryCaps c).length) ∧
      f06CheckIndexBounds rows (f06Targets f05B5BoundaryCaps 3).length = true ∧
      f06CheckIndexBounds pivots (f06Columns f05B5BoundaryCaps c).length = true ∧
      f06CheckProjectedRows f05B5BoundaryCaps c 3 seed rows pivots.toList minor (List.finRange 45) = true ∧
      unitUpperTriangularBits (pivotSweep minor) = true := by
    change (decide (45 = min (f06Targets f05B5BoundaryCaps 3).length (f06Columns f05B5BoundaryCaps c).length) &&
      (f06CheckIndexBounds rows (f06Targets f05B5BoundaryCaps 3).length &&
        (f06CheckIndexBounds pivots (f06Columns f05B5BoundaryCaps c).length &&
          (f06CheckProjectedRows f05B5BoundaryCaps c 3 seed rows pivots.toList minor (List.finRange 45) &&
            unitUpperTriangularBits (pivotSweep minor))))) = true at hv
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using hv
  exact ⟨seed, f06ArchiveRankOfCheckedDet f05B5BoundaryCaps c 3 seed (by decide +kernel)
    rows pivots minor hs.1 hs.2.1 hs.2.2.1 [List.finRange 45] (by simp)
    (by rw [List.all_cons, List.all_nil, Bool.and_true]; exact hs.2.2.2.1)
    (determinantOneOfCheckedPivotSweep minor hs.2.2.2.2)⟩

/-- Any width-covering tuple contains one of the exactly checked tuples
component by component. No bound is imposed on the input multiplicities. -/
public theorem f05B5Boundary_reduceCover (m l p : Nat) (hD : 45 ≤ 20 * m + 6 * l + p) :
    ∃ a b, a ≤ m ∧ b ≤ l ∧ 45 - 20 * a - 6 * b ≤ p ∧
      a ≤ 3 ∧ b ≤ f05CeilDiv (45 - 20 * a) 6 := by
  let a := min m 3
  let b := min l (f05CeilDiv (45 - 20 * a) 6)
  refine ⟨a, b, min_le_left _ _, min_le_left _ _, ?_, min_le_right _ _, min_le_right _ _⟩
  by_cases hm : m ≤ 3
  · have ha : a = m := min_eq_left hm
    by_cases hl : l ≤ f05CeilDiv (45 - 20 * a) 6
    · have hb : b = l := min_eq_left hl
      rw [ha, hb]
      omega
    · have hb : b = f05CeilDiv (45 - 20 * a) 6 := min_eq_right (by omega)
      have hcl : ∀ x : Nat, x ≤ 6 * f05CeilDiv x 6 := by
        intro x
        unfold f05CeilDiv
        have hx := Nat.div_add_mod x 6
        have hr := Nat.mod_lt x (by decide : 0 < 6)
        split <;> omega
      have h := hcl (45 - 20 * a)
      rw [hb]
      omega
  · have ha : a = 3 := min_eq_right (by omega)
    rw [ha]
    omega

end PublicationFormalization.H1053
