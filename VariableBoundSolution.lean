module

public import PublicationFormalization.H1053.MonomialVariableB

namespace H1053Companion

open PublicationFormalization.H1053

public theorem corollary_6_7 {K ι : Type*} [Field K] [Infinite K]
    [CharZero K] [Fintype ι] (cs : List Nat) (b : ι → Nat) (B : Nat)
    (hc : ∀ a ∈ cs, 1 ≤ a) (hB : 3 ≤ B) (hb : ∀ i, b i ≤ B)
    (hn : B ^ 2 + 3 * B < 2 * cs.length + 1) :
    F06MixedHilbertSumFormula K cs b ∧ F06JointRegularHilbertFormula K cs b :=
  h1053MonomialVariableB_T1 cs b B hc hB hb hn

#print axioms corollary_6_7

end H1053Companion
