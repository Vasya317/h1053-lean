module

public import PublicationFormalization.H1053.F05B5FiniteIncidence

namespace PublicationFormalization.H1053

private theorem shadowEntry (caps : List Nat) (n s : Nat) (hs : s < 4) :
    ((List.range 4).map (fun i => (f06Powers caps 2).countP fun w =>
      (((f06Targets caps 4).reverse.take n).take (n - i)).any (f05MonomialDivides w)))[s]! =
      f05B5Shadow caps (n - s) := by
  rw [getElem!_pos _ _ (by simpa using hs), List.getElem_map, List.getElem_range,
    f05B5Shadow, List.take_take, min_eq_left (Nat.sub_le n s)]

/-- This exact finite row belongs to the replay, not to an unrelated list
with the same minimum. -/
public theorem f05B5PositiveLinearKernel_margin_mem (n c s m l : Nat)
    (hs : 1 ≤ s ∧ s ≤ 3) :
    let q := n - c
    let caps := List.replicate q 1 ++ List.replicate c 2
    let H := f05B5Hilbert q c 3
    let M := f05B5Hilbert q c 2
    let T := f05B5CoordinateMax q c 3 s
    0 < T → m ≤ f05CeilDiv H M → l ≤ f05CeilDiv H n →
    (((m * f05B5Shadow caps (n - s) + l * (n - s) + (H - m * M - l * n) : Nat) : Int) -
      f05B5LinearStratumDimension n s T) ∈ f05B5ProfileMargins n c := by
  dsimp only
  intro hT hm hl
  simp only [f05B5ProfileMargins, List.mem_append]
  left
  left
  apply List.mem_flatMap.mpr
  refine ⟨s - 1, List.mem_range.mpr (by omega), ?_⟩
  simp only [show s - 1 + 1 = s by omega, ite_eq_right (Nat.ne_of_gt hT)]
  apply List.mem_flatMap.mpr
  refine ⟨m, List.mem_range.mpr (Nat.lt_succ_of_le hm), ?_⟩
  apply List.mem_map.mpr
  refine ⟨l, List.mem_range.mpr (Nat.lt_succ_of_le hl), ?_⟩
  rw [shadowEntry _ _ _ (by omega)]

/-- The two dimensions for the full-linear-rank case are kept distinct.
For either admissible type every small quadratic count has a checked row. -/
public theorem f05B5FullLinearRank_margin_mem (n c k m : Nat) (cubic : Bool) :
    let q := n - c
    let caps := List.replicate q 1 ++ List.replicate c 2
    let H := f05B5Hilbert q c 3
    let M := f05B5Hilbert q c 2
    let d := if cubic then f05B5QuadraticCubicDimension H (f05B5Hilbert q (c - 1) 3) M k
      else f05B5QuadraticOnlyDimension n c H (f05B5Hilbert (q - 2) c 3) (q.choose 2) k
    1 ≤ k → k ≤ M - f05B5Shadow caps n → (if cubic then 0 < c else 2 ≤ q) →
    m ≤ f05CeilDiv H M →
    ((f05CoverageCost H M (M - k) m : Int) - d) ∈ f05B5ProfileMargins n c := by
  dsimp only
  intro hk hkb htype hm
  simp only [f05B5ProfileMargins, List.mem_append]
  left
  right
  apply List.mem_flatMap.mpr
  refine ⟨k - 1, List.mem_range.mpr ?_, ?_⟩
  · rw [shadowEntry _ _ 0 (by decide), Nat.sub_zero]
    omega
  · simp only [show k - 1 + 1 = k by omega]
    apply List.mem_flatMap.mpr
    refine ⟨m, List.mem_range.mpr (Nat.lt_succ_of_le hm), ?_⟩
    cases cubic
    · simp only [Bool.false_eq_true, ↓reduceIte] at htype ⊢
      rw [List.mem_append]
      left
      rw [ite_eq_left htype]
      exact List.mem_singleton_self _
    · simp only [↓reduceIte] at htype ⊢
      rw [List.mem_append]
      right
      rw [ite_eq_left htype]
      exact List.mem_singleton_self _

/-- In the positive-linear-kernel case the checked finite strict inequality
applies to every width-covering list of quadratic, linear and direct blocks. -/
public theorem f05B5PositiveLinearKernel_unbounded (n c s m l p : Nat)
    (hs : 1 ≤ s ∧ s ≤ 3) (hn : 0 < n)
    (hchecks : ∀ x ∈ f05B5ProfileMargins n c, 0 < x) :
    let q := n - c
    let caps := List.replicate q 1 ++ List.replicate c 2
    let H := f05B5Hilbert q c 3
    let M := f05B5Hilbert q c 2
    let T := f05B5CoordinateMax q c 3 s
    0 < M → 0 < T → H ≤ m * M + l * n + p →
    f05B5LinearStratumDimension n s T <
      ((m * f05B5Shadow caps (n - s) + l * (n - s) + p : Nat) : Int) := by
  let q := n - c
  let caps := List.replicate q 1 ++ List.replicate c 2
  let H := f05B5Hilbert q c 3
  let M := f05B5Hilbert q c 2
  let T := f05B5CoordinateMax q c 3 s
  let r := f05B5Shadow caps (n - s)
  change 0 < M → 0 < T → H ≤ m * M + l * n + p →
    f05B5LinearStratumDimension n s T < ((m * r + l * (n - s) + p : Nat) : Int)
  intro hM hT hcover
  let a := min m (f05CeilDiv H M)
  let b := min l (f05CeilDiv H n)
  have hx : (((a * r + b * (n - s) + (H - a * M - b * n) : Nat) : Int) -
      f05B5LinearStratumDimension n s T) ∈ f05B5ProfileMargins n c :=
    f05B5PositiveLinearKernel_margin_mem n c s a b hs hT (min_le_right _ _) (min_le_right _ _)
  have hbound : ((a * r + b * (n - s) + (H - a * M - b * n) : Nat) : Int) ≤
      ((m * r + l * (n - s) + p : Nat) : Int) :=
    Int.ofNat_le.mpr (f05ClampTwoBlockCover H M n r (n - s) m l p hM hn hcover)
  have hpos := hchecks _ hx
  omega

/-- When the linear rank is full, the other two finite dimension checks
are likewise valid for unbounded multiplicities. -/
public theorem f05B5FullLinearRank_unbounded (n c k m l p : Nat) (cubic : Bool)
    (hchecks : ∀ x ∈ f05B5ProfileMargins n c, 0 < x) :
    let q := n - c
    let caps := List.replicate q 1 ++ List.replicate c 2
    let H := f05B5Hilbert q c 3
    let M := f05B5Hilbert q c 2
    let d := if cubic then f05B5QuadraticCubicDimension H (f05B5Hilbert q (c - 1) 3) M k
      else f05B5QuadraticOnlyDimension n c H (f05B5Hilbert (q - 2) c 3) (q.choose 2) k
    0 < M → 1 ≤ k → k ≤ M - f05B5Shadow caps n → (if cubic then 0 < c else 2 ≤ q) →
    H ≤ m * M + l * n + p → d < ((m * (M - k) + l * n + p : Nat) : Int) := by
  let q := n - c
  let caps := List.replicate q 1 ++ List.replicate c 2
  let H := f05B5Hilbert q c 3
  let M := f05B5Hilbert q c 2
  let d := if cubic then f05B5QuadraticCubicDimension H (f05B5Hilbert q (c - 1) 3) M k
    else f05B5QuadraticOnlyDimension n c H (f05B5Hilbert (q - 2) c 3) (q.choose 2) k
  change 0 < M → 1 ≤ k → k ≤ M - f05B5Shadow caps n → (if cubic then 0 < c else 2 ≤ q) →
    H ≤ m * M + l * n + p → d < ((m * (M - k) + l * n + p : Nat) : Int)
  intro hM hk hkb htype hcover
  let a := min m (f05CeilDiv H M)
  have hx : ((f05CoverageCost H M (M - k) a : Int) - d) ∈ f05B5ProfileMargins n c :=
    f05B5FullLinearRank_margin_mem n c k a cubic hk hkb htype (min_le_right _ _)
  have hbound : (f05CoverageCost H M (M - k) a : Int) ≤ ((m * (M - k) + l * n + p : Nat) : Int) :=
    Int.ofNat_le.mpr (f05ClampFullLinearCover H M n (M - k) m l p hM hcover)
  have hpos := hchecks _ hx
  omega

end PublicationFormalization.H1053
