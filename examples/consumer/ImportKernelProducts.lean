module

import PublicationFormalization.H1053.FixedCokernelMixedMinimum

open PublicationFormalization.H1053
open scoped BigOperators

namespace H1053Consumer

variable {I : Type*} [Fintype I]

private noncomputable abbrev cap := f05MixedCap 1 2
private noncomputable abbrev A := f06CapLayer ℚ cap
private noncomputable abbrev multiplication := f06CapLayer_mul ℚ cap
private abbrev degrees : I → ℕ := fun _ => 1
private theorem complement : 3 + 1 = f06Weight cap := by rw [f05MixedCap_weight]

private theorem mixedThreshold : (((1 : Polynomial ℤ) + Polynomial.X + Polynomial.X^2)^1 *
    (1+Polynomial.X)^0).coeff 1 = 1 := by
  have constant : (1 : Polynomial ℤ).coeff 1 = 0 :=
    Polynomial.coeff_one.trans (ite_eq_right (by decide))
  simp only [pow_one, pow_zero, mul_one, Polynomial.coeff_add, constant]
  norm_num [Polynomial.coeff_X_pow]

private theorem quadraticMinimum :
    ∀ w : A 2, w ≠ 0 → 1 ≤ Module.finrank ℚ (h1053GradedMultiply A multiplication 1 2 w).range := by
  have minimum := (h1053FixedCokernel_mixedMinimum (K := ℚ) 1 2 2 1 (by decide)).1
  intro w nonzero
  have bound := minimum w nonzero
  change (((1 : Polynomial ℤ) + Polynomial.X + Polynomial.X^2)^1 * (1+Polynomial.X)^0).coeff 1 ≤
    (Module.finrank ℚ (h1053GradedMultiply A multiplication 1 2 w).range : ℤ) at bound
  rw [mixedThreshold] at bound
  exact_mod_cast bound

/-- In the mixed cubic and square quotient, Corollary 8.3 gives two
criteria for kernel products to vanish. The ordinary bound applies if
the invariant source equals the kernel. The mixed bound applies if the
sum of the coordinate budgets is at most the kernel dimension. -/
theorem mixedKernelProductsFromZeroBudget
    (order : MonomialOrder (Fin (1+2))) (fits : ∀ i : I, degrees i ≤ 3) (f : ∀ i : I, A (3-degrees i))
    (maximum : ∀ g, Module.finrank ℚ (h1053FixedCokernel_gradedFamily A multiplication degrees fits g).range ≤
      Module.finrank ℚ (h1053FixedCokernel_gradedFamily A multiplication degrees fits f).range)
    (i j : I) :
    letI : FiniteDimensional ℚ (A 3) := h1053FixedCokernel_capLayer_finite cap 3
    let F := h1053FixedCokernel_gradedFamily A multiplication degrees fits
    let U := (F f).range
    let Q := (F f).ker
    let pair := h1053GradedSocleDualEquiv A multiplication (f06CapLayer_one ℚ cap)
      (h1053FixedCokernel_capTop cap) (h1053FixedCokernel_capNoLower cap) complement
    let W := U.dualAnnihilator.comap pair.toLinearMap
    let V := Submodule.pi Set.univ (fun k : I => h1053FixedCokernel_gradedCapAnn cap (degrees k) 1 W)
    let budget := ∑ k : I, (Module.finrank ℚ (A (degrees k)) * Module.finrank ℚ U) / Module.finrank ℚ (A 1)
    (V = Q ∨ budget ≤ Module.finrank ℚ Q) →
      ∀ q q' : Q, (q.val i).val * (q'.val j).val = (0 : F06CapQuotient ℚ cap) := by
  intro F U Q pair W V budget condition
  rcases condition with same | budgetSmall
  · have zero : Module.finrank ℚ Q * (Module.finrank ℚ V - Module.finrank ℚ Q) < 1 := by
      have dimensions : Module.finrank ℚ V = Module.finrank ℚ Q :=
        congrArg (fun T : Submodule ℚ (∀ k : I, A (degrees k)) => Module.finrank ℚ T) same
      rw [dimensions, Nat.sub_self, Nat.mul_zero]
      decide
    exact h1053FixedCokernel_kernelProducts_zero cap order 3 1 complement degrees fits f maximum
      i j 1 quadraticMinimum (Or.inl zero)
  · have zero : Module.finrank ℚ Q * (budget - Module.finrank ℚ Q) <
        ((((1 : Polynomial ℤ) + Polynomial.X + Polynomial.X^2)^1 * (1+Polynomial.X)^0).coeff 1).toNat := by
      rw [Nat.sub_eq_zero_of_le budgetSmall, Nat.mul_zero, mixedThreshold]
      decide
    refine h1053FixedCokernel_mixedKernelProducts_zero 1 2 3 1 order (by decide) degrees fits f maximum
      i j (show 1+1+1 ≤ 4 from by decide) ?_
    right
    have firstPower : min 1 ((2*1+2-(degrees i+degrees j))/2) = 1 := by norm_num [degrees]
    have secondPower : 2*1+2-(degrees i+degrees j) - 2*min 1 ((2*1+2-(degrees i+degrees j))/2) = 0 := by
      norm_num [degrees]
    rw [secondPower, firstPower]
    change Module.finrank ℚ Q * (budget - Module.finrank ℚ Q) <
      ((((1 : Polynomial ℤ) + Polynomial.X + Polynomial.X^2)^1 * (1+Polynomial.X)^0).coeff 1).toNat
    exact zero

#print axioms mixedKernelProductsFromZeroBudget

end H1053Consumer
