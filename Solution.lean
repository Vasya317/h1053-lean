module

public import PublicationFormalization.H1053.QuadLinearHilbertSeries

namespace H1053Companion

open PublicationFormalization.H1053

universe k t

public theorem theorem_1_1 {K : Type k} {I : Type t}
    [Field K] [CharZero K] [Infinite K] [Fintype I] (n B : Nat) (hN : 2*B<n)
    (b : I → Nat) (hb : ∀ i,b i≤B) :
    F06MixedHilbertSumFormula K (List.replicate n 1) b ∧
      F06JointRegularHilbertFormula K (List.replicate n 1) b :=
  h1053QuadraticFull n B hN b hb

end H1053Companion
