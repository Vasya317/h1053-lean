module

public import PublicationFormalization.H1053.F06CapGradedTransfer

namespace PublicationFormalization.H1053

/-- In the actual truncated polynomial quotient, multiplication by the
power of the sum of the variables is injective between the specified layers.
The cap vector consists of the defining pure-power degrees minus one. -/
public theorem h1053MonomialLefschetzManuscript {n : Nat} {K : Type*} [Field K] [CharZero K]
    (cap : F06Exponent n) (u t : Nat) (hut : u ≤ t) (hwindow : t ≤ f06Weight cap - u) :
    Function.Injective (f02Shift (f06CapLayer K cap) (f06CapLayer_mul K cap)
      (f06CapLayer_one K cap) (f06CapLefschetzElement K cap) u t hut) := by
  have h : u + t ≤ f06Weight cap := by omega
  exact (f06CapLefschetzWindow (K := K) cap u t hut).1 h

#print axioms h1053MonomialLefschetzManuscript

end PublicationFormalization.H1053
