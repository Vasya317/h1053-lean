module

import PublicationFormalization.H1053.FixedCokernelMonomialTheorem

open PublicationFormalization.H1053
open scoped BigOperators

namespace H1053Consumer

variable {R I : Type*} [CommRing R] [Algebra ℚ R] [Fintype I]

/-- A tuple of products lies in the relation space exactly when every
coordinate lies in its own product span. This turns the relation-space
identity in Lemma 8.1 into a membership test. -/
theorem gradedRelationMembership (A : ℕ → Submodule ℚ R) (multiplication : F02GradedMultiplication A)
    (u : ℕ) (a : I → ℕ) (W : Submodule ℚ (A u)) (z : ∀ i, A (a i+u)) :
    z ∈ Submodule.span ℚ (Set.range fun x : (∀ i, A (a i)) × W =>
      (fun i => h1053GradedMultiply A multiplication (a i) u x.2.val (x.1 i))) ↔
    ∀ i, z i ∈ Submodule.span ℚ (Set.range fun x : A (a i) × W =>
      h1053GradedMultiply A multiplication (a i) u x.2.val x.1) := by
  rw [h1053FixedCokernel_gradedRelationSpace_eq A multiplication a W]
  constructor
  · intro member i
    exact Submodule.mem_pi.mp member i (Set.mem_univ _)
  · intro coordinate
    exact Submodule.mem_pi.mpr fun i _ => coordinate i

/-- If the invariant source is exactly the kernel, the product budget in
Lemma 8.1 forces the span of product classes in the quotient to have
dimension zero. -/
theorem zeroProductBudgetWhenInvariantIsKernel
    (A : ℕ → Submodule ℚ R) (multiplication : F02GradedMultiplication A) (one : (1 : R) ∈ A 0)
    (finite : ∀ j, FiniteDimensional ℚ (A j)) {N d u : ℕ}
    (top : A N ≃ₗ[ℚ] ℚ) (step : H1053NoLowerSocle A N) (sumDegree : d+u = N)
    (a : I → ℕ) (fits : ∀ i, a i ≤ d) (f : ∀ i, A (d-a i))
    (maximum : ∀ g, Module.finrank ℚ (h1053FixedCokernel_gradedFamily A multiplication a fits g).range ≤
      Module.finrank ℚ (h1053FixedCokernel_gradedFamily A multiplication a fits f).range) :
    letI : FiniteDimensional ℚ (A d) := finite d
    let F := h1053FixedCokernel_gradedFamily A multiplication a fits
    let U := (F f).range
    let W := U.dualAnnihilator.comap (h1053GradedSocleDualEquiv A multiplication one top step sumDegree).toLinearMap
    let V := h1053FixedCokernel_invariantSource F U
    let J := Submodule.span ℚ (Set.range fun x : (∀ i, A (a i)) × W =>
      (fun i => h1053GradedMultiply A multiplication (a i) u x.2.val (x.1 i)))
    let S := Submodule.span ℚ (Set.range fun x : (F f).ker × A u =>
      J.mkQ (fun i => h1053GradedMultiply A multiplication (a i) u x.2 (x.1.val i)))
    V = (F f).ker → Module.finrank ℚ S = 0 := by
  intro F U W V J S equal
  have bound := (h1053FixedCokernel_gradedProductBudget A multiplication one finite top step sumDegree
    a fits f maximum).2
  change Module.finrank ℚ S ≤ Module.finrank ℚ (F f).ker *
    (Module.finrank ℚ V - Module.finrank ℚ (F f).ker) at bound
  have dimensions : Module.finrank ℚ V = Module.finrank ℚ (F f).ker :=
    congrArg (fun T : Submodule ℚ (∀ i, A (a i)) => Module.finrank ℚ T) equal
  rw [dimensions, Nat.sub_self, Nat.mul_zero] at bound
  exact Nat.eq_zero_of_le_zero bound

/-- On the monomial quotient, the separate invariant-source estimate in
Lemma 8.1 gives dimension zero when the image of the family has rank zero. -/
theorem monomialInvariantSourceZeroRank {n : ℕ} (cap : F06Exponent n) (order : MonomialOrder (Fin n))
    (d u : ℕ) (sumDegree : d+u = f06Weight cap)
    (a : I → ℕ) (fits : ∀ i, a i ≤ d) (f : ∀ i, f06CapLayer ℚ cap (d-a i))
    (maximum : ∀ g, Module.finrank ℚ (h1053FixedCokernel_gradedFamily
      (f06CapLayer ℚ cap) (f06CapLayer_mul ℚ cap) a fits g).range ≤
      Module.finrank ℚ (h1053FixedCokernel_gradedFamily
        (f06CapLayer ℚ cap) (f06CapLayer_mul ℚ cap) a fits f).range) :
    let A := f06CapLayer ℚ cap
    let m := f06CapLayer_mul ℚ cap
    letI : FiniteDimensional ℚ (A d) := h1053FixedCokernel_capLayer_finite cap d
    let U := (h1053FixedCokernel_gradedFamily A m a fits f).range
    let p := h1053GradedSocleDualEquiv A m (f06CapLayer_one ℚ cap)
      (h1053FixedCokernel_capTop cap) (h1053FixedCokernel_capNoLower cap) sumDegree
    let W := U.dualAnnihilator.comap p.toLinearMap
    let V := Submodule.pi Set.univ (fun i => h1053FixedCokernel_gradedCapAnn cap (a i) u W)
    Module.finrank ℚ U = 0 → Module.finrank ℚ V = 0 := by
  intro A m U p W V zero
  have bound := (h1053FixedCokernel_monomialTheorem cap order d u sumDegree a fits f maximum).2.2
  change Module.finrank ℚ V ≤ ∑ i, (Module.finrank ℚ (A (a i)) * Module.finrank ℚ U) /
    Module.finrank ℚ (A u) at bound
  simp only [zero, Nat.mul_zero, Nat.zero_div, Finset.sum_const_zero] at bound
  exact Nat.eq_zero_of_le_zero bound

#print axioms gradedRelationMembership
#print axioms zeroProductBudgetWhenInvariantIsKernel
#print axioms monomialInvariantSourceZeroRank

end H1053Consumer
