module

public import PublicationFormalization.H1053.F05B6LargeHilbertSeries
public import PublicationFormalization.H1053.F06JointRegularLargeDimension

/-!
# Exact Lean type of Theorem 1.1

The deliberate hole is the Comparator challenge, not part of the Lake library.
The imported modules supply the published meanings of the two conclusions;
they do not import the theorem being checked.
-/

set_option warningAsError false

namespace H1053Companion

open PublicationFormalization.H1053

universe k t

public theorem theorem_1_1 {K : Type k} {I : Type t}
    [Field K] [CharZero K] [Infinite K] [Fintype I] (n B : Nat) (hN : 2*B<n)
    (b : I → Nat) (hb : ∀ i,b i≤B) :
    F06MixedHilbertSumFormula K (List.replicate n 1) b ∧
      F06JointRegularHilbertFormula K (List.replicate n 1) b := by
  sorry

end H1053Companion
