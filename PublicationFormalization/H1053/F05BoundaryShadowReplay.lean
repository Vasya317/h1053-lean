module

public import PublicationFormalization.H1053.F05B5FiniteIncidence
import Mathlib.Data.List.Sublists
import Init.Data.Nat.Bitwise.Lemmas

namespace PublicationFormalization.H1053

/-- The bits of a mask represent the exact listed indices, without
carrying between positions or relying on a machine word-size bound. -/
@[expose] public def f05IndexMask (indices : List Nat) : Nat :=
  indices.foldr (fun i m => (2 ^ i) ||| m) 0

public theorem f05IndexMask_bit (indices : List Nat) (i : Nat) :
    (f05IndexMask indices).testBit i = true ↔ i ∈ indices := by
  induction indices with
  | nil => simp [f05IndexMask]
  | cons j js ih =>
    change (((2 ^ j) ||| f05IndexMask js).testBit i = true) ↔ i ∈ j :: js
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr_left eq_comm

@[expose] public def f05SurvivingMasks (forbidden masks : List Nat) : List Nat :=
  masks.filter fun m => forbidden.all (fun i => !m.testBit i)

/-- Branch over every choice of `k` missing indices. Pruning is allowed
only when all extensions have at most `bound` remaining rows, or when
there are too few remaining choices to reach `k`. -/
@[expose] public def f05CheckAllMissing (bound : Nat) : List Nat → Nat → List Nat → Bool
  | [], k, masks => (masks.length ≤ bound) || (0 < k)
  | i :: rest, k, masks =>
    if masks.length ≤ bound ∨ rest.length + 1 < k then true
    else match k with
      | 0 => false
      | j + 1 => f05CheckAllMissing bound rest j (masks.filter fun m => !m.testBit i) &&
          f05CheckAllMissing bound rest (j + 1) masks

public theorem f05CheckAllMissing_sound (bound : Nat) (indices banned : List Nat) (k : Nat)
    (masks : List Nat) (hsub : List.Sublist banned indices) (hlen : banned.length = k)
    (hcheck : f05CheckAllMissing bound indices k masks = true) :
    (f05SurvivingMasks banned masks).length ≤ bound := by
  induction indices generalizing k masks banned with
  | nil =>
    have hk : k = 0 := by have h := hsub.length_le; simp only [List.length_nil] at h; omega
    have hb : masks.length ≤ bound := by simpa [f05CheckAllMissing, hk] using hcheck
    exact (List.length_filter_le _ _).trans hb
  | cons i rest ih =>
    by_cases hs : masks.length ≤ bound
    · exact (List.length_filter_le _ _).trans hs
    · have hi : ¬ rest.length + 1 < k := by
        have h := hsub.length_le
        rw [hlen, List.length_cons] at h
        omega
      cases k with
      | zero => simp [f05CheckAllMissing, hs] at hcheck
      | succ k =>
        have hbranches : f05CheckAllMissing bound rest k (masks.filter fun m => !m.testBit i) = true ∧
            f05CheckAllMissing bound rest (k + 1) masks = true := by
          simpa only [f05CheckAllMissing, hs, false_or, hi, ↓reduceIte, Bool.and_eq_true] using hcheck
        rcases List.sublist_cons_iff.mp hsub with h | ⟨tail, rfl, h⟩
        · exact ih banned (k + 1) masks h hlen hbranches.2
        ·
          have hh := ih tail k (masks.filter fun m => !m.testBit i) h (Nat.succ.inj hlen) hbranches.1
          simpa only [f05SurvivingMasks, List.all_cons, List.filter_filter, Bool.and_comm] using hh

@[expose] public def f05B5BoundaryCaps : List Nat := [2, 2, 2, 2, 2, 1]

@[expose] public def f05B5BoundaryMasks : List Nat :=
  let src := f06Powers f05B5BoundaryCaps 2
  (f06Powers f05B5BoundaryCaps 7).map fun t =>
    f05IndexMask ((List.range src.length).filter fun j => f05MonomialDivides src[j]! t)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem boundaryRun : f05CheckAllMissing 5 (List.range 20) 7 f05B5BoundaryMasks = true := by
  decide +kernel

public theorem f05B5Boundary_allMissing (banned : List Nat)
    (hsub : List.Sublist banned (List.range 20)) (hlen : banned.length = 7) :
    (f05SurvivingMasks banned f05B5BoundaryMasks).length ≤ 5 :=
  f05CheckAllMissing_sound 5 (List.range 20) banned 7 _ hsub hlen boundaryRun

public theorem f05B5Boundary_inventory :
    (f06Powers f05B5BoundaryCaps 2).length = 20 ∧ f05B5BoundaryMasks.length = 75 ∧
    ((List.range 20).sublistsLen 7).length = 77520 := by
  rw [List.length_sublistsLen]
  decide +kernel

public theorem f05B5Boundary_achievesFive :
    (f05SurvivingMasks [0, 1, 2, 3, 5, 9, 14] f05B5BoundaryMasks).length = 5 := by
  decide +kernel

end PublicationFormalization.H1053
