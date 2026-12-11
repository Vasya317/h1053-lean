module

public import PublicationFormalization.H1053.F05B5CompactCoverReplay
import Mathlib.Tactic.IntervalCases

namespace PublicationFormalization.H1053

/-- Dimension bound of the actual paired-fiber charts, without any
additional saving from a determinantal condition. -/
@[expose] public def f05B5DeficientBudget (n c k : Nat) (touchesCubic : Bool) : Nat :=
  let q := n - c
  let H := f05B5Hilbert q c 3
  if touchesCubic then
    (f05B5Hilbert q c 2 - k) + (H - f05B5Hilbert q (c - 1) 3 - 1)
  else q.choose 2 - k + (H - f05B5Hilbert (q - 2) c 3 - 1)

@[expose] public def f05B5DeficientMarginCheck (n c : Nat) (touchesCubic : Bool) : Bool :=
  let q := n - c
  let H := f05B5Hilbert q c 3
  let M := f05B5Hilbert q c 2
  let R := (n - 3).choose 2 + c
  let bound := min (M - R) (if touchesCubic then M else q.choose 2)
  if (if touchesCubic then 0 < c else 2 ≤ q) then
    (List.range bound).all fun j =>
      let k := j + 1
      (B5Grid.compact H M H).all fun a =>
        decide (f05B5DeficientBudget n c k touchesCubic < f05CoverageCost H M (M - k) a)
  else true

@[expose] public def f05B5DeficientMarginsOK (n c : Nat) : Bool :=
  f05B5DeficientMarginCheck n c false && f05B5DeficientMarginCheck n c true

@[expose] public def f05B5DeficientExceptionsAt (n : Nat) : List Nat :=
  (List.range (n + 1)).filter fun c => decide (11 ≤ n + c) && !f05B5DeficientMarginsOK n c

@[expose] public def f05B5ExpectedDeficientExceptions (n : Nat) : List Nat :=
  ([[5,6], [4,5,6,7], [3,4,5,6], [2,3,4], [1,2], [0,1], [0], [], [], [], [], [], [], []] :
    List (List Nat))[n - 6]?.getD []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
/-- This is a classification of the sufficient estimates, not a list
of rank counterexamples. -/
public theorem f05B5DeficientExceptionsAt_eq (n : Nat) (h6 : 6 ≤ n) (h19 : n ≤ 19) :
    f05B5DeficientExceptionsAt n = f05B5ExpectedDeficientExceptions n := by
  interval_cases n <;> decide +kernel

public theorem f05B5DeficientMarginsOK_of_not_exception (n c : Nat)
    (h6 : 6 ≤ n) (h19 : n ≤ 19) (hc : c ≤ n) (hN : 11 ≤ n + c)
    (h : c ∉ f05B5ExpectedDeficientExceptions n) : f05B5DeficientMarginsOK n c = true := by
  cases he : f05B5DeficientMarginsOK n c with
  | true => rfl
  | false =>
    apply False.elim
    apply h
    rw [← f05B5DeficientExceptionsAt_eq n h6 h19]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le hc), by simp [hN, he]⟩

/-- Use the exact quadratic-kernel dimension and the leading bound to
transfer a checked margin to any covering multiplicities. -/
public theorem f05B5Deficient_strict (n c k m l p : Nat) (touchesCubic : Bool)
    (hcheck : f05B5DeficientMarginCheck n c touchesCubic = true)
    (hk : 1 ≤ k) (htype : if touchesCubic then 0 < c else 2 ≤ n - c) :
    let q := n - c
    let H := f05B5Hilbert q c 3
    let M := f05B5Hilbert q c 2
    0 < M → k ≤ M - ((n - 3).choose 2 + c) →
      k ≤ (if touchesCubic then M else q.choose 2) → H ≤ m * M + l * n + p →
        f05B5DeficientBudget n c k touchesCubic < m * (M - k) + l * n + p := by
  let q := n - c
  let H := f05B5Hilbert q c 3
  let M := f05B5Hilbert q c 2
  change 0 < M → k ≤ M - ((n - 3).choose 2 + c) →
      k ≤ (if touchesCubic then M else q.choose 2) → H ≤ m * M + l * n + p → _
  intro hM hR hK hw
  let a := min m (f05CeilDiv H M)
  obtain ⟨b, hb, hcost⟩ := f05NearestLinearCover H M (M - k) a hM (Nat.sub_le _ _)
  have hb' : b ∈ B5Grid.compact H M H := by
    simpa only [B5Grid.compact, ite_eq_right (Nat.ne_of_gt hM), List.mem_cons,
      List.not_mem_nil, or_false] using hb
  unfold f05B5DeficientMarginCheck at hcheck
  rw [ite_eq_left htype] at hcheck
  have hindex : k - 1 < min (M - ((n - 3).choose 2 + c)) (if touchesCubic then M else q.choose 2) := by
    have h := le_min hR hK
    omega
  have hrow := List.all_eq_true.mp hcheck (k - 1) (List.mem_range.mpr hindex)
  rw [show k - 1 + 1 = k by omega] at hrow
  have hstrict := of_decide_eq_true (List.all_eq_true.mp hrow b hb')
  exact (hstrict.trans_le hcost).trans_le (f05ClampFullLinearCover H M n (M - k) m l p hM hw)

end PublicationFormalization.H1053
