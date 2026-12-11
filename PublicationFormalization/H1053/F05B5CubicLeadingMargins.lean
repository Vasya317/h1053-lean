module

public import PublicationFormalization.H1053.F05B5CompactCoverReplay
import Mathlib.Tactic.IntervalCases

namespace PublicationFormalization.H1053

/-- Positive linear-annihilator margin on the actual covering list. -/
@[expose] public def F05B5PositiveMarginBounds (n c m l p : Nat) : Prop :=
  let H := f05B5Hilbert (n - c) c 3
  let M := f05B5Hilbert (n - c) c 2
  ∀ s, 1 ≤ s ∧ s ≤ 3 →
    let T := f05B5CoordinateMax (n - c) c 3 s
    0 < M → 0 < T → H ≤ m * M + l * n + p →
      f05B5LinearStratumDimension n s T <
        (↑(m * ((n - 3).choose 2 + c) + l * (n - s) + p) : Int)

@[expose] public def f05B5LeadingLinearMarginCheck (n c : Nat) : Bool :=
  let q := n - c
  let H := f05B5Hilbert q c 3
  let M := f05B5Hilbert q c 2
  let r := (n - 3).choose 2 + c
  (List.range 3).all fun z =>
    let s := z + 1
    let T := f05B5CoordinateMax q c 3 s
    if T = 0 then true else
      (List.range (f05CeilDiv H M + 1)).all fun m =>
        (B5Grid.compact (H - m * M) n H).all fun l =>
          decide (f05B5LinearStratumDimension n s T <
            (↑(m * r + f05CoverageCost (H - m * M) n (n - s) l) : Int))

@[expose] public def f05B5LeadingLinearMarginsAt (n : Nat) : Bool :=
  ((List.range (n + 1)).filter fun c => 11 ≤ n + c).all (f05B5LeadingLinearMarginCheck n)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
public theorem f05B5LeadingLinearMarginsAt_pass (n : Nat) (h₆ : 6 ≤ n) (h₁₉ : n ≤ 19) :
    f05B5LeadingLinearMarginsAt n = true := by
  interval_cases n <;> decide +kernel

/-- All width-covering multiplicities satisfy the strict positive-linear-
kernel margin with the residual leading-monomial bound, without a shadow
theorem. The check covers exactly the finite profiles of §13. -/
public theorem f05B5LeadingLinear_strict (n c s m l p : Nat) (h₆ : 6 ≤ n) (h₁₉ : n ≤ 19)
    (hc : c ≤ n) (hN : 11 ≤ n + c) (hs : 1 ≤ s ∧ s ≤ 3) :
    let H := f05B5Hilbert (n - c) c 3
    let M := f05B5Hilbert (n - c) c 2
    let T := f05B5CoordinateMax (n - c) c 3 s
    0 < M → 0 < T → H ≤ m * M + l * n + p →
      f05B5LinearStratumDimension n s T <
        (↑(m * ((n - 3).choose 2 + c) + l * (n - s) + p) : Int) := by
  let H := f05B5Hilbert (n - c) c 3
  let M := f05B5Hilbert (n - c) c 2
  let T := f05B5CoordinateMax (n - c) c 3 s
  let r := (n - 3).choose 2 + c
  change 0 < M → 0 < T → H ≤ m * M + l * n + p →
    f05B5LinearStratumDimension n s T < (↑(m * r + l * (n - s) + p) : Int)
  intro hM hT hw
  let a := min m (f05CeilDiv H M)
  let b := min l (f05CeilDiv H n)
  have hn : 0 < n := by omega
  obtain ⟨k, hk, hcost⟩ := f05NearestLinearCover (H - a * M) n (n - s) b hn (Nat.sub_le _ _)
  have hk' : k ∈ B5Grid.compact (H - a * M) n H := by
    simpa only [B5Grid.compact, ite_eq_right (Nat.ne_of_gt hn), List.mem_cons,
      List.not_mem_nil, or_false] using hk
  have hprof := List.all_eq_true.mp (f05B5LeadingLinearMarginsAt_pass n h₆ h₁₉) c
    (List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le hc), decide_eq_true hN⟩)
  unfold f05B5LeadingLinearMarginCheck at hprof
  have hrow := List.all_eq_true.mp hprof (s - 1) (List.mem_range.mpr (by omega))
  rw [show s - 1 + 1 = s by omega, ite_eq_right (Nat.ne_of_gt hT)] at hrow
  have hm := List.all_eq_true.mp hrow a (List.mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _)))
  have hsmall := of_decide_eq_true (List.all_eq_true.mp hm k hk')
  have hbound := f05ClampTwoBlockCover H M n r (n - s) m l p hM hn hw
  change a * r + b * (n - s) + (H - a * M - b * n) ≤ m * r + l * (n - s) + p at hbound
  change f05B5LinearStratumDimension n s T < (↑(a * r + f05CoverageCost (H - a * M) n (n - s) k) : Int) at hsmall
  apply hsmall.trans_le
  apply Int.ofNat_le.mpr
  unfold f05CoverageCost at hcost ⊢
  omega

public theorem f05B5Finite_positiveMarginBounds (n c m l p : Nat)
    (h6 : 6 ≤ n) (h19 : n ≤ 19) (hc : c ≤ n) (hN : 11 ≤ n + c) :
    F05B5PositiveMarginBounds n c m l p :=
  fun s hs => f05B5LeadingLinear_strict n c s m l p h6 h19 hc hN hs

end PublicationFormalization.H1053
